-- | Postal identity, authorship, routing, and provenance oracles.
module Axioma.Post
  ( postTopic,
  )
where

import Axioma.Common (Verbosity (..), checkAxiom)
import Circuit.Axioma.Test (Axiom, assert)
import Circuit.Post

p0, p1 :: Post String String
p0 = mkPost 0 ["alice"] ["bob"] "zero"
p1 = mkPost 1 ["bob"] ["alice", "carol"] "one"

postAxioms :: [Axiom]
postAxioms =
  [ assert
      "a fresh post carries its committed stamp, authors, routes, payload, and no claimed provenance"
      ( (stamp p0, from p0, to p0, edge p0, post p0)
          == (0, ["alice"], ["bob"], [], "zero")
      ),
    assert
      "a reply cites the actual parent stamp and readdresses its audience"
      ( let r = replyTo 2 ["carol"] p1 "reply"
         in stamp r == 2
              && from r == ["carol"]
              && to r == ["bob", "alice"]
              && edge r == [1]
              && post r == "reply"
      ),
    assert
      "reply addressing excludes every reply author without selecting a primary author"
      ( let parent = mkPost 0 ["alice", "bob"] ["carol", "bob"] () :: Post String ()
            r = replyTo 1 ["bob", "carol"] parent ()
         in from r == ["bob", "carol"]
              && to r == ["alice"]
              && edge r == [0]
      ),
    assert
      "anonymous authorship supplies no additional reply address"
      ( let parent = mkPost 0 [] ["room"] () :: Post String ()
            r = replyTo 1 ["bob"] parent ()
         in from parent == []
              && to r == ["room"]
      ),
    assert
      "multiple authors are preserved as independent claims"
      ( let p = mkPost 0 ["a", "b"] ["room"] () :: Post String ()
         in from p == ["a", "b"]
              && deliversTo p ["room"]
              && not (deliversTo p ["a"])
              && not (deliversTo p ["b"])
      ),
    assert
      "delivery uses only explicit routes"
      ( let p = mkPost 0 ["a"] ["room"] () :: Post String ()
         in deliversTo p ["room"]
              && not (deliversTo p ["a"])
              && not (deliversTo p ["other"])
      ),
    assert
      "empty routes deliver nowhere and invoke no default"
      ( let p = mkPost 0 ["a"] [] () :: Post String ()
         in not (any (deliversTo p) [[], ["a"], ["room"], [""]])
      ),
    assert
      "provenance is exactly the producer's claim, including an unresolvable reference"
      ( let p = Post 8 ["a"] [] [3, 7] () :: Post String ()
            root = mkPost 9 ["a"] [] () :: Post String ()
         in edge p == [3, 7]
              && all (< stamp p) (edge p)
              && edge root == []
      ),
    assert
      "payload mapping preserves identity, authorship, routes, and provenance"
      ( let p = Post 4 ["a", "b"] ["room"] [1, 3] "body" :: Post String String
            q = reverse <$> p
         in stamp q == stamp p
              && from q == from p
              && to q == to p
              && edge q == edge p
              && post q == "ydob"
      )
  ]

postTopic :: Verbosity -> IO [Bool]
postTopic verbosity = mapM (checkAxiom verbosity) postAxioms
