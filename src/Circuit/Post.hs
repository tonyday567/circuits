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
--
-- @PostGraph@ stores every relation as a 'Set', so it has set semantics:
-- ingest is duplicate-tolerant, duplicates collapse, and 'toPosts' returns
-- each relation in canonical ascending order. 'emptyGraph' is the empty value
-- but there is no 'Monoid' instance because combining two graphs with a
-- conflicting payload for one stamp needs an explicit policy.
module Circuit.Post
  ( Post (..),
    OPost (..),
    closePost,
    replyFrom,
    replyAll,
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

-- | One post with a committed ancestry node. Empty authorship supplies no reply
-- address. Empty routing supplies no destination. Empty provenance claims no
-- causal parents.
data Post stamp f name post = Post
  { from :: f name,
    to :: f name,
    node :: stamp,
    edge :: f stamp,
    post :: post
  }
  deriving (Eq, Ord, Show, Functor)

-- | An open post fragment awaiting its ancestry node identity. Authors,
-- routes, claimed parent edges, and payload are already fixed in the resulting
-- @Post@. In isolation, the parent stamps are opaque references to an external
-- ancestry graph: this fragment cannot resolve them, establish acyclicity,
-- compute ancestry, or allocate its own fresh identity. A commit runner supplies
-- that identity and the graph context in which the claims are interpreted.
data OPost stamp f name post = OPost (f name) (f name) (f stamp) post
  deriving (Eq, Ord, Show, Functor)

-- | Supply an open post's node identity. Graph validation remains with the
-- commit runner.
--
-- >>> let p = closePost 0 (OPost ["alice"] ["bob"] [] "hi") :: Post Natural [] String String
-- >>> (node p, from p, to p, edge p, post p)
-- (0,["alice"],["bob"],[],"hi")
closePost :: stamp -> OPost stamp f name post -> Post stamp f name post
closePost identity (OPost authors routes provenance content) =
  Post authors routes identity provenance content

-- | Open a reply to the parent authors and cite the parent node.
--
-- >>> let p = Post ["alice"] ["bob", "carol"] 0 [] () :: Post Natural [] String ()
-- >>> let r = closePost 1 (replyFrom ["bob"] p ())
-- >>> (node r, from r, to r, edge r)
-- (1,["bob"],["alice"],[0])
replyFrom :: [name] -> Post stamp [] name oldPost -> post -> OPost stamp [] name post
replyFrom authors (Post parentAuthors _ parent _ _) content = OPost authors parentAuthors [parent] content

-- | Open a reply to every parent author and destination, excluding every author
-- of the reply, and cite every parent node. No parents gives an unaddressed root
-- reply.
--
-- >>> let p = Post ["alice"] ["bob", "carol"] 0 [] () :: Post Natural [] String ()
-- >>> let r = closePost 1 (replyAll ["bob"] [p] ())
-- >>> (node r, from r, to r, edge r)
-- (1,["bob"],["alice","carol"],[0])
replyAll :: (Eq name, Foldable f) => [name] -> f (Post stamp [] name oldPost) -> post -> OPost stamp [] name post
replyAll authors parents content =
  OPost authors audience (foldMap (pure . node) parents) content
  where
    audience = filter (`notElem` authors) (foldMap (\p -> from p <> to p) parents)

-- | Payload-bearing post vertices, name vertices, and their three relations.
-- The graph is polymorphic in the stamp type. Authorship and routing are
-- directed relations and may contain cycles. Provenance edges are claims about
-- other post vertices; this graph records them without requiring resolvable
-- parents or rejecting cycles. Each stamp identifies at most one payload.
-- Metadata can ride in the payload, for example @(UTCTime, Text)@ for the
-- JSONL wire graph.
--
-- All relation fields are sets, so ingestion is duplicate-tolerant: repeated
-- authors, routes, or edges collapse, and 'toPosts' emits each relation once
-- in canonical ascending order.
data PostGraph stamp name p = PostGraph
  { posts :: Map stamp p,
    names :: Set name,
    provenance :: Set (stamp, stamp),
    routes :: Set (stamp, name),
    authors :: Set (name, stamp)
  }
  deriving (Eq, Show)

-- | The empty post graph: no posts, names, provenance edges, routes, or
-- authors. This is a plain value, not a 'Monoid' identity.
emptyGraph :: PostGraph stamp name p
emptyGraph = PostGraph Map.empty Set.empty Set.empty Set.empty Set.empty

-- | Insert a fresh post. A duplicate stamp is rejected without changing the
-- graph. Repeated names or relation entries in the post collapse into the
-- graph's sets.
insertPost ::
  (Ord stamp, Ord name) =>
  Post stamp [] name p ->
  PostGraph stamp name p ->
  Either stamp (PostGraph stamp name p)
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
    identity = node p

-- | Build a post graph from a list of posts by inserting them in order with
-- 'insertPost'. Returns @Left@ at the first duplicate stamp without applying
-- that insertion; otherwise returns the resulting graph.
--
-- This is @Control.Monad.foldM@ over @Either stamp@ (which short-circuits on
-- the first duplicate), not a @foldMap@: 'insertPost' is partial and a monoid
-- fold would need a duplicate-conflict policy.
fromPosts ::
  (Ord stamp, Ord name) =>
  [Post stamp [] name p] ->
  Either stamp (PostGraph stamp name p)
fromPosts = foldM (flip insertPost) emptyGraph

-- | The identity following the greatest post vertex, for 'Natural'-stamped
-- graphs (the wire-graph stamp type).
nextStamp :: PostGraph Natural name p -> Natural
nextStamp = maybe 0 (succ . fst) . Map.lookupMax . posts

-- | Project posts in ascending stamp order, with canonical relation ordering:
-- authors, routes, and provenance edges are deduplicated and sorted.
toPosts :: (Ord stamp) => PostGraph stamp name p -> [Post stamp [] name p]
toPosts graph =
  [ Post
      (Map.findWithDefault [] identity authorsByPost)
      (Map.findWithDefault [] identity routesByPost)
      identity
      (Map.findWithDefault [] identity provenanceByPost)
      payload
  | (identity, payload) <- Map.toList (posts graph)
  ]
  where
    authorsByPost = Map.fromListWith (flip (<>)) [(identity, [name]) | (name, identity) <- Set.toList (authors graph)]
    routesByPost = Map.fromListWith (flip (<>)) [(identity, [name]) | (identity, name) <- Set.toList (routes graph)]
    provenanceByPost = Map.fromListWith (flip (<>)) [(child, [parent]) | (parent, child) <- Set.toList (provenance graph)]
