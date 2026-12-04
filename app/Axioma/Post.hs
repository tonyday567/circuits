-- | Postal identity, authorship, routing, and provenance oracles.
module Axioma.Post
  ( postTopic,
  )
where

import Axioma.Common (Verbosity (..), checkAxiom)
import Circuit.Axioma.Test (Axiom, assert)
import Circuit.Post
import Circuit.Post.Graph (fromPosts, fromStamped, insertPost, nextStamp, toPosts, toStamped)
import Data.Tuple (Solo)

p0, p1 :: Post [] String String
p0 = mkPost 0 ["alice"] ["bob"] "zero"
p1 = mkPost 1 ["bob"] ["alice", "carol"] "one"

postAxioms :: [Axiom]
postAxioms =
  [ assert
      "a fresh post carries its committed stamp, authors, routes, payload, and no claimed provenance"
      ( let body = stamped p0
         in (stamp p0, from (addressed body), to (addressed body), from (edged body), to (edged body), post body)
              == (0, ["alice"], ["bob"], [], [], "zero")
      ),
    assert
      "a reply cites the actual parent stamp and readdresses its audience"
      ( let r = replyTo 2 ["carol"] p1 "reply"
            body = stamped r
         in stamp r == 2
              && from (addressed body) == ["carol"]
              && to (addressed body) == ["bob", "alice"]
              && to (edged body) == [1]
              && post body == "reply"
      ),
    assert
      "reply addressing excludes every reply author without selecting a primary author"
      ( let parent = mkPost 0 ["alice", "bob"] ["carol", "bob"] () :: Post [] String ()
            r = replyTo 1 ["bob", "carol"] parent ()
            body = stamped r
         in from (addressed body) == ["bob", "carol"]
              && to (addressed body) == ["alice"]
              && to (edged body) == [0]
      ),
    assert
      "anonymous authorship supplies no additional reply address"
      ( let parent = mkPost 0 [] ["room"] () :: Post [] String ()
            r = replyTo 1 ["bob"] parent ()
         in from (addressed (stamped parent)) == []
              && to (addressed (stamped r)) == ["room"]
      ),
    assert
      "multiple authors are preserved as independent claims"
      ( let p = mkPost 0 ["a", "b"] ["room"] () :: Post [] String ()
         in from (addressed (stamped p)) == ["a", "b"]
              && deliversTo p ["room"]
              && not (deliversTo p ["a"])
              && not (deliversTo p ["b"])
      ),
    assert
      "Maybe and Solo select zero-or-one and exactly-one addressing"
      ( let p = mkPost 0 (Just "a") (Just "room") () :: Post Maybe String ()
            emptyRoutes = mkPost 0 (Just "a") Nothing () :: Post Maybe String ()
            one = Addressed (pure "a") (pure "room") :: Addressed Solo String
         in deliversTo p ["room"]
              && not (deliversTo emptyRoutes ["room"])
              && from one == pure "a"
              && to one == pure "room"
      ),
    assert
      "delivery uses only explicit routes"
      ( let p = mkPost 0 ["a"] ["room"] () :: Post [] String ()
         in deliversTo p ["room"]
              && not (deliversTo p ["a"])
              && not (deliversTo p ["other"])
      ),
    assert
      "empty routes deliver nowhere and invoke no default"
      ( let p = mkPost 0 ["a"] [] () :: Post [] String ()
         in not (any (deliversTo p) [[], ["a"], ["room"], [""]])
      ),
    assert
      "provenance is exactly the producer's claim, including an unresolvable reference"
      ( let p = Stamped 8 (PostF (Addressed ["a"] []) (Addressed [] [3, 7]) ()) :: Post [] String ()
            root = mkPost 9 ["a"] [] () :: Post [] String ()
         in to (edged (stamped p)) == [3, 7]
              && all (< stamp p) (to (edged (stamped p)))
              && to (edged (stamped root)) == []
      ),
    assert
      "payload mapping preserves identity, authorship, routes, and provenance"
      ( let p = Stamped 4 (PostF (Addressed ["a", "b"] ["room"]) (Addressed [] [1, 3]) "body") :: Post [] String String
            q = (fmap . fmap) reverse p
            body = stamped q
         in stamp q == stamp p
              && addressed body == addressed (stamped p)
              && edged body == edged (stamped p)
              && post body == "ydob"
      ),
    assert
      "post graphs round trip posts, names, routes, and provenance"
      ( let p2 = Stamped 2 (PostF (Addressed ["carol"] ["room"]) (Addressed [] [1, 7]) "two")
         in (toPosts <$> fromPosts [p0, p1, p2]) == Right [p0, p1, p2]
              && (nextStamp <$> fromPosts [p0, p1, p2]) == Right 3
      ),
    assert
      "post graphs reject duplicate stamp identity"
      ((insertPost p0 =<< fromPosts [p0]) == Left 0),
    assert
      "post graphs preserve per-stamp metadata through the wire projection"
      ( let rows = [Stamped "meta-zero" p0, Stamped "meta-one" p1]
         in (toStamped <$> fromStamped rows) == Right rows
      )
  ]

postTopic :: Verbosity -> IO [Bool]
postTopic verbosity = mapM (checkAxiom verbosity) postAxioms
