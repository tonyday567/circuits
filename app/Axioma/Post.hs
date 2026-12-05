-- | Postal identity, authorship, routing, and provenance oracles.
module Axioma.Post
  ( postTopic,
  )
where

import Axioma.Common (Verbosity (..), checkAxiom)
import Circuit.Axioma.Test (Axiom, assert)
import Circuit.Post
import Circuit.Post.Graph (fromPosts, insertPost, nextStamp, toPosts)
import Data.Tuple (Solo)
import Numeric.Natural (Natural)

p0, p1 :: Post Natural [] String String
p0 = pendingPost ["alice"] ["bob"] "zero" 0
p1 = pendingPost ["bob"] ["alice", "carol"] "one" 1

postAxioms :: [Axiom]
postAxioms =
  [ assert
      "a fresh post carries its committed stamp, authors, routes, payload, and no claimed provenance"
      ( (stamp p0, from p0, to p0, edge p0, post p0)
          == (0, ["alice"], ["bob"], [], "zero")
      ),
    assert
      "a reply addresses the parent's authors and cites its stamp"
      ( let r = replyFrom 2 ["carol"] p1 "reply"
         in stamp r == 2
              && from r == ["carol"]
              && to r == ["bob"]
              && edge r == [1]
              && post r == "reply"
      ),
    assert
      "reply-all cites the parent and readdresses its audience"
      ( let r = replyAll 2 ["carol"] (Just p1) "reply"
         in stamp r == 2
              && from r == ["carol"]
              && to r == ["bob", "alice"]
              && edge r == [1]
              && post r == "reply"
      ),
    assert
      "reply-all cites every parent and combines their audiences"
      ( let pA = Post 0 ["a"] ["query"] [] () :: Post Natural [] String ()
            pB = Post 1 ["b"] ["other"] [] () :: Post Natural [] String ()
            r = replyAll 2 ["query"] [pA, pB] ()
         in to r == ["a", "b", "other"]
              && edge r == [0, 1]
      ),
    assert
      "reply-all excludes every reply author without selecting a primary author"
      ( let parent = Post 0 ["alice", "bob"] ["carol", "bob"] [] () :: Post Natural [] String ()
            r = replyAll 1 ["bob", "carol"] [parent] ()
         in from r == ["bob", "carol"]
              && to r == ["alice"]
              && edge r == [0]
      ),
    assert
      "anonymous authorship supplies no additional reply-all address"
      ( let parent = Post 0 [] ["room"] [] () :: Post Natural [] String ()
            r = replyAll 1 ["bob"] [parent] ()
         in from parent == []
              && to r == ["room"]
      ),
    assert
      "multiple authors are preserved as independent claims"
      ( let p = Post 0 ["a", "b"] ["room"] [] () :: Post Natural [] String ()
         in from p == ["a", "b"]
              && deliversTo p ["room"]
              && not (deliversTo p ["a"])
              && not (deliversTo p ["b"])
      ),
    assert
      "Maybe and Solo select zero-or-one and exactly-one addressing"
      ( let p = Post 0 (Just "a") (Just "room") Nothing () :: Post Natural Maybe String ()
            emptyRoutes = Post 0 (Just "a") Nothing Nothing () :: Post Natural Maybe String ()
            one = Post 0 (pure "a") (pure "room") (pure 0) () :: Post Natural Solo String ()
         in deliversTo p ["room"]
              && not (deliversTo emptyRoutes ["room"])
              && from one == pure "a"
              && to one == pure "room"
      ),
    assert
      "delivery uses only explicit routes"
      ( let p = Post 0 ["a"] ["room"] [] () :: Post Natural [] String ()
         in deliversTo p ["room"]
              && not (deliversTo p ["a"])
              && not (deliversTo p ["other"])
      ),
    assert
      "empty routes deliver nowhere and invoke no default"
      ( let p = Post 0 ["a"] [] [] () :: Post Natural [] String ()
         in not (any (deliversTo p) [[], ["a"], ["room"], [""]])
      ),
    assert
      "provenance is exactly the producer's claim, including an unresolvable reference"
      ( let p = Post 8 ["a"] [] [3, 7] () :: Post Natural [] String ()
            root = Post 9 ["a"] [] [] () :: Post Natural [] String ()
         in edge p == [3, 7]
              && all (< stamp p) (edge p)
              && edge root == []
      ),
    assert
      "payload mapping preserves identity, authorship, routes, and provenance"
      ( let p = Post 4 ["a", "b"] ["room"] [1, 3] "body" :: Post Natural [] String String
            q = fmap reverse p
         in stamp q == stamp p
              && from q == from p
              && to q == to p
              && edge q == edge p
              && post q == "ydob"
      ),
    assert
      "post graphs round trip posts, names, routes, and provenance"
      ( let p2 = Post 2 ["carol"] ["room"] [1, 7] "two" :: Post Natural [] String String
         in (toPosts <$> fromPosts [p0, p1, p2]) == Right [p0, p1, p2]
              && (nextStamp <$> fromPosts [p0, p1, p2]) == Right 3
      ),
    assert
      "post graphs reject duplicate stamp identity"
      ((insertPost p0 =<< fromPosts [p0]) == Left 0),
    assert
      "post graphs preserve per-stamp pair metadata through the wire projection"
      ( let rows = [("meta-zero", p0), ("meta-one", p1)]
            graph = fromPosts [fmap (meta,) p | (meta, p) <- rows]
            project p = let (meta, payload) = post p in (meta, p {post = payload})
         in (map project . toPosts <$> graph) == Right rows
      )
  ]

postTopic :: Verbosity -> IO [Bool]
postTopic verbosity = mapM (checkAxiom verbosity) postAxioms
