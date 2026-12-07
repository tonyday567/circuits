-- | Posts as the product of explicit name relations and claimed ancestry.
--
-- Authorship and routing form a directed post/name graph. That graph need not
-- be acyclic, and empty routing invokes no default audience. A stamp identifies
-- an ancestry node, while edges claim its parents. Following those parents
-- backwards is a tail-first read through prior conversation: a reader can stop
-- after any prefix without traversing the whole graph. With multiple parents,
-- the stored ancestry relation is a DAG with possible sharing, and its backward
-- unfolding from one post is a tree. 'insertPost' rejects duplicate stamps; it
-- does not resolve parent references or reject ancestry cycles.
--
-- Address cardinality and ancestry cardinality answer different questions.
-- Multiple authors or recipients do not imply multiple parents, and independent
-- container choices can represent those concerns independently.
module Circuit.Post
  ( Post (..),
    PendingPost,
    pendingPost,
    replyFrom,
    replyAll,
    deliversTo,
    PostGraph (..),
    emptyGraph,
    fromPosts,
    insertPost,
    nextStamp,
    toPosts,
  )
where

import Control.Monad (foldM)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Numeric.Natural (Natural)

-- $setup
-- >>> import Circuit.Post
-- >>> import Numeric.Natural (Natural)

-- | One post. Empty authorship supplies no reply address. Empty routing
-- supplies no destination. Empty provenance claims no causal parents.
data Post stamp f name post = Post
  { stamp :: stamp,
    from :: f name,
    to :: f name,
    edge :: f stamp,
    post :: post
  }
  deriving (Eq, Ord, Show, Functor)

-- | An open post fragment awaiting its ancestry node identity. Authors,
-- routes, claimed parent edges, and payload are already fixed in the resulting
-- 'Post'. In isolation, the parent stamps are opaque references to an external
-- ancestry graph: this fragment cannot resolve them, establish acyclicity,
-- compute ancestry, or allocate its own fresh identity. A commit runner supplies
-- that identity and the graph context in which the claims are interpreted.
type PendingPost stamp f name p = stamp -> Post stamp f name p

-- | Construct a root post once its commit stamp is supplied. A root has no
-- claimed parent edges; use 'replyFrom' for one author-directed parent or
-- 'replyAll' for any foldable collection of parents.
--
-- >>> let p = pendingPost ["alice"] ["bob"] "hi" 0 :: Post Natural [] String String
-- >>> (stamp p, from p, to p, edge p, post p)
-- (0,["alice"],["bob"],[],"hi")
pendingPost :: (Monoid (f stamp)) => f name -> f name -> p -> PendingPost stamp f name p
pendingPost authors routes content identity = Post identity authors routes mempty content

-- | Reply to the parent authors and cite the parent stamp.
--
-- >>> let p = Post 0 ["alice"] ["bob", "carol"] [] () :: Post Natural [] String ()
-- >>> let r = replyFrom 1 ["bob"] p ()
-- >>> (stamp r, from r, to r, edge r)
-- (1,["bob"],["alice"],[0])
replyFrom :: stamp -> [name] -> Post stamp [] name oldPost -> post -> Post stamp [] name post
replyFrom identity authors (Post parent parentAuthors _ _ _) content = Post identity authors parentAuthors [parent] content

-- | Reply to every parent author and destination, excluding every author of
-- the reply, and cite every parent stamp. No parents gives an unaddressed root
-- reply.
--
-- >>> let p = Post 0 ["alice"] ["bob", "carol"] [] () :: Post Natural [] String ()
-- >>> let r = replyAll 1 ["bob"] [p] ()
-- >>> (stamp r, from r, to r, edge r)
-- (1,["bob"],["alice","carol"],[0])
replyAll :: (Eq name, Foldable f) => stamp -> [name] -> f (Post stamp [] name oldPost) -> post -> Post stamp [] name post
replyAll identity authors parents content =
  Post identity authors audience (foldMap (pure . stamp) parents) content
  where
    audience = filter (`notElem` authors) (foldMap (\p -> from p <> to p) parents)

-- | Whether any subscription occurs in the explicit routes.
--
-- Empty routes match no subscription. There is no null, discard, or broadcast
-- sentinel in this predicate; wire compatibility conventions belong to codecs.
deliversTo :: (Eq name, Foldable f) => Post stamp f name post -> [name] -> Bool
deliversTo p subs = any (`elem` to p) subs

-- | Payload-bearing post vertices, name vertices, and their three relations.
-- Authorship and routing are directed relations and may contain cycles.
-- Provenance edges are claims about other post vertices; this graph records
-- them without requiring resolvable parents or rejecting cycles. Each stamp
-- identifies at most one payload. Metadata can ride in the payload, for example
-- @(UTCTime, Text)@ for the JSONL wire graph.
data PostGraph name p = PostGraph
  { posts :: Map Natural p,
    names :: Set name,
    provenance :: Set (Natural, Natural),
    routes :: Set (Natural, name),
    authors :: Set (name, Natural)
  }
  deriving (Eq, Show)

emptyGraph :: PostGraph name p
emptyGraph = PostGraph Map.empty Set.empty Set.empty Set.empty Set.empty

-- | Insert a fresh post. A duplicate stamp is rejected without changing the graph.
insertPost :: (Ord name) => Post Natural [] name p -> PostGraph name p -> Either Natural (PostGraph name p)
insertPost p graph
  | Map.member identity (posts graph) = Left identity
  | otherwise =
      Right
        PostGraph
          { posts = Map.insert identity (post p) (posts graph),
            names = Set.union (Set.fromList (from p <> to p)) (names graph),
            provenance = Set.union (Set.fromList [(parent, identity) | parent <- edge p]) (provenance graph),
            routes = Set.union (Set.fromList [(identity, name) | name <- to p]) (routes graph),
            authors = Set.union (Set.fromList [(name, identity) | name <- from p]) (authors graph)
          }
  where
    identity = stamp p

fromPosts :: (Ord name) => [Post Natural [] name p] -> Either Natural (PostGraph name p)
fromPosts = foldM (flip insertPost) emptyGraph

-- | The identity following the greatest post vertex.
nextStamp :: PostGraph name p -> Natural
nextStamp = maybe 0 (succ . fst) . Map.lookupMax . posts

-- | Project posts in ascending stamp order, with canonical relation ordering.
toPosts :: PostGraph name p -> [Post Natural [] name p]
toPosts graph =
  [ Post
      identity
      (Map.findWithDefault [] identity authorsByPost)
      (Map.findWithDefault [] identity routesByPost)
      (Map.findWithDefault [] identity provenanceByPost)
      payload
  | (identity, payload) <- Map.toList (posts graph)
  ]
  where
    authorsByPost = Map.fromListWith (flip (<>)) [(identity, [name]) | (name, identity) <- Set.toList (authors graph)]
    routesByPost = Map.fromListWith (flip (<>)) [(identity, [name]) | (identity, name) <- Set.toList (routes graph)]
    provenanceByPost = Map.fromListWith (flip (<>)) [(child, [parent]) | (parent, child) <- Set.toList (provenance graph)]
