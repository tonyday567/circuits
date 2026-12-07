-- | A bipartite post/name graph with post-to-post provenance.
module Circuit.Post.Graph
  ( PostGraph (..),
    emptyGraph,
    fromPosts,
    insertPost,
    nextStamp,
    toPosts,
  )
where

import Circuit.Post
import Control.Monad (foldM)
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as Map
import Data.Set (Set)
import Data.Set qualified as Set
import Numeric.Natural (Natural)

-- | Payload-bearing post vertices, name vertices, and their three relations.
-- Authorship and routing are directed relations and may contain cycles.
-- Provenance edges are claims about other post vertices; this graph records
-- them without requiring resolvable parents or proving acyclicity. Each stamp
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
