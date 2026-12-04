-- | A bipartite post/name graph with post-to-post provenance.
module Circuit.Post.Graph
  ( PostGraph (..),
    emptyGraph,
    fromPosts,
    fromStamped,
    insertPost,
    insertStamped,
    nextStamp,
    toPosts,
    toStamped,
  )
where

import Circuit.Post
import Control.Monad (foldM)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set

-- | Payload-bearing post vertices, name vertices, and their three relations.
-- Each stamp identifies at most one payload. Metadata can ride in the payload,
-- for example @Stamped UTCTime Text@ for the JSONL wire graph.
data PostGraph name p = PostGraph
  { posts :: Map Stamp p,
    names :: Set name,
    provenance :: Set (Stamp, Stamp),
    routes :: Set (Stamp, name),
    authors :: Set (name, Stamp)
  }
  deriving (Eq, Show)

emptyGraph :: PostGraph name p
emptyGraph = PostGraph Map.empty Set.empty Set.empty Set.empty Set.empty

-- | Insert a fresh post. A duplicate stamp is rejected without changing the graph.
insertPost :: (Ord name) => Post [] name p -> PostGraph name p -> Either Stamp (PostGraph name p)
insertPost p graph
  | Map.member identity (posts graph) = Left identity
  | otherwise =
      Right
        PostGraph
          { posts = Map.insert identity (post body) (posts graph),
            names = Set.union (Set.fromList (from addressing <> to addressing)) (names graph),
            provenance = Set.union (Set.fromList [(parent, identity) | parent <- to edges]) (provenance graph),
            routes = Set.union (Set.fromList [(identity, name) | name <- to addressing]) (routes graph),
            authors = Set.union (Set.fromList [(name, identity) | name <- from addressing]) (authors graph)
          }
  where
    identity = stamp p
    body = stamped p
    addressing = addressed body
    edges = edged body

insertStamped :: (Ord name) => Stamped meta (Post [] name p) -> PostGraph name (Stamped meta p) -> Either Stamp (PostGraph name (Stamped meta p))
insertStamped (Stamped meta p) = insertPost (fmap (fmap (Stamped meta)) p)

fromPosts :: (Ord name) => [Post [] name p] -> Either Stamp (PostGraph name p)
fromPosts = foldM (flip insertPost) emptyGraph

fromStamped :: (Ord name) => [Stamped meta (Post [] name p)] -> Either Stamp (PostGraph name (Stamped meta p))
fromStamped = foldM (flip insertStamped) emptyGraph

-- | The identity following the greatest post vertex.
nextStamp :: PostGraph name p -> Stamp
nextStamp = maybe 0 (succ . fst) . Map.lookupMax . posts

-- | Project posts in ascending stamp order, with canonical relation ordering.
toPosts :: PostGraph name p -> [Post [] name p]
toPosts graph =
  [ Stamped
      identity
      ( PostF
          ( Addressed
              (Map.findWithDefault [] identity authorsByPost)
              (Map.findWithDefault [] identity routesByPost)
          )
          (Addressed [] (Map.findWithDefault [] identity provenanceByPost))
          payload
      )
  | (identity, payload) <- Map.toList (posts graph)
  ]
  where
    authorsByPost = Map.fromListWith (flip (<>)) [(identity, [name]) | (name, identity) <- Set.toList (authors graph)]
    routesByPost = Map.fromListWith (flip (<>)) [(identity, [name]) | (identity, name) <- Set.toList (routes graph)]
    provenanceByPost = Map.fromListWith (flip (<>)) [(child, [parent]) | (parent, child) <- Set.toList (provenance graph)]

toStamped :: PostGraph name (Stamped meta p) -> [Stamped meta (Post [] name p)]
toStamped graph =
  [ Stamped meta ((\body -> body {post = payload}) <$> p)
  | p <- toPosts graph,
    let Stamped meta payload = post (stamped p)
  ]
