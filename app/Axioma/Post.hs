-- | Postal identity, authorship, routing, and provenance oracles.
module Axioma.Post
  ( postTopic,
  )
where

import Circuit.Axioma.Test (Axiom, Verbosity (..), assert, checkAxiom, enumFunctions, pairBoolFns, pairDoubleFns)
import Circuit.Post
import Control.Monad (when)
import Data.Tuple (Solo)
import Numeric.Natural (Natural)

-- | Local test predicate: does any subscription occur in the post's explicit
-- routes? @deliversTo@ used to live in Circuit.Post; it moved to free-agent,
-- and the Post topic keeps its own copy for the wire-adjacent checks.
deliversTo :: (Eq name, Foldable f) => Post stamp f name post -> [name] -> Bool
deliversTo p subs = any (`elem` to p) subs

p0, p1 :: Post Natural [] String String
p0 = closePost 0 (OPost ["alice"] ["bob"] [] "zero")
p1 = closePost 1 (OPost ["bob"] ["alice", "carol"] [] "one")

-- | The empty graph has every field empty and no posts; fromPosts on [] gives
-- it back and nextStamp is 0. Also pins a non-Natural stamp (Int) through the
-- generic PostGraph storage and projection.
emptyGraphOk :: Bool
emptyGraphOk =
  null (posts g)
    && null (names g)
    && null (provenance g)
    && null (routes g)
    && null (authors g)
    && toPosts g == []
    && nextStamp g == 0
    && fromPosts ([] :: [Post Natural [] String ()]) == Right g
  where
    g = emptyGraph :: PostGraph Natural String ()

genericStampOk :: Bool
genericStampOk =
  let p = Post ["a"] ["b"] 0 [1, 2] "x" :: Post Int [] String String
   in (toPosts <$> fromPosts [p]) == Right [p]

postAxioms :: [Axiom]
postAxioms =
  [ assert
      "closing an open root supplies its node and preserves authors, routes, payload, and empty provenance"
      ( (node p0, from p0, to p0, edge p0, post p0)
          == (0, ["alice"], ["bob"], [], "zero")
      ),
    assert
      "an open reply addresses the parent's authors and cites its node"
      ( let r = closePost 2 (replyFrom ["carol"] p1 "reply")
         in node r == 2
              && from r == ["carol"]
              && to r == ["bob"]
              && edge r == [1]
              && post r == "reply"
      ),
    assert
      "reply-all cites the parent and readdresses its audience"
      ( let r = closePost 2 (replyAll ["carol"] (Just p1) "reply")
         in node r == 2
              && from r == ["carol"]
              && to r == ["bob", "alice"]
              && edge r == [1]
              && post r == "reply"
      ),
    assert
      "reply-all cites every parent and combines their audiences"
      ( let pA = Post ["a"] ["query"] 0 [] () :: Post Natural [] String ()
            pB = Post ["b"] ["other"] 1 [] () :: Post Natural [] String ()
            r = closePost 2 (replyAll ["query"] [pA, pB] ())
         in to r == ["a", "b", "other"]
              && edge r == [0, 1]
      ),
    assert
      "reply-all excludes every reply author without selecting a primary author"
      ( let parent = Post ["alice", "bob"] ["carol", "bob"] 0 [] () :: Post Natural [] String ()
            r = closePost 1 (replyAll ["bob", "carol"] [parent] ())
         in from r == ["bob", "carol"]
              && to r == ["alice"]
              && edge r == [0]
      ),
    assert
      "anonymous authorship supplies no additional reply-all address"
      ( let parent = Post [] ["room"] 0 [] () :: Post Natural [] String ()
            r = closePost 1 (replyAll ["bob"] [parent] ())
         in from parent == []
              && to r == ["room"]
      ),
    assert
      "multiple authors are preserved as independent claims"
      ( let p = Post ["a", "b"] ["room"] 0 [] () :: Post Natural [] String ()
         in from p == ["a", "b"]
              && deliversTo p ["room"]
              && not (deliversTo p ["a"])
              && not (deliversTo p ["b"])
      ),
    assert
      "Maybe and Solo select zero-or-one and exactly-one addressing"
      ( let p = Post (Just "a") (Just "room") 0 Nothing () :: Post Natural Maybe String ()
            emptyRoutes = Post (Just "a") Nothing 0 Nothing () :: Post Natural Maybe String ()
            one = Post (pure "a") (pure "room") 0 (pure 0) () :: Post Natural Solo String ()
         in deliversTo p ["room"]
              && not (deliversTo p ["a"])
              && not (deliversTo emptyRoutes ["room"])
              && deliversTo one ["room"]
              && not (deliversTo one ["other"])
      ),
    assert
      "reply-all with no parents is an unaddressed root reply"
      ( let r = closePost 0 (replyAll ["alice"] [] "root" :: OPost Natural [] String String)
         in node r == 0
              && from r == ["alice"]
              && to r == []
              && edge r == []
              && post r == "root"
      ),
    assert
      "delivery uses only explicit routes"
      ( let p = Post ["a"] ["room"] 0 [] () :: Post Natural [] String ()
         in deliversTo p ["room"]
              && not (deliversTo p ["a"])
              && not (deliversTo p ["other"])
      ),
    assert
      "empty routes deliver nowhere and invoke no default"
      ( let p = Post ["a"] [] 0 [] () :: Post Natural [] String ()
         in not (any (deliversTo p) [[], ["a"], ["room"], [""]])
      ),
    assert
      "post graphs accept unresolved provenance references and cycles without resolving them"
      ( let p = Post ["a"] [] 8 [3, 7] () :: Post Natural [] String ()
            root = Post ["a"] [] 9 [] () :: Post Natural [] String ()
            a = Post ["a"] [] 0 [1] () :: Post Natural [] String ()
            b = Post ["b"] [] 1 [0] () :: Post Natural [] String ()
            unresolved = fromPosts [p, root]
            cyclic = fromPosts [a, b]
         in case (unresolved, cyclic) of
              (Right g, Right c) ->
                toPosts g == [p, root]
                  && nextStamp g == 10
                  && toPosts c == [a, b]
                  && nextStamp c == 2
              _ -> False
      ),
    assert
      "payload mapping preserves identity, authorship, routes, and provenance"
      ( let p = Post ["a", "b"] ["room"] 4 [1, 3] "body" :: Post Natural [] String String
            q = fmap reverse p
         in node q == node p
              && from q == from p
              && to q == to p
              && edge q == edge p
              && post q == "ydob"
      ),
    assert
      "post graphs round trip posts, names, routes, and provenance"
      ( let p2 = Post ["carol"] ["room"] 2 [1, 7] "two" :: Post Natural [] String String
         in (toPosts <$> fromPosts [p0, p1, p2]) == Right [p0, p1, p2]
              && (nextStamp <$> fromPosts [p0, p1, p2]) == Right 3
      ),
    assert
      "post graphs reject duplicate node identity"
      ((insertPost p0 =<< fromPosts [p0]) == Left 0),
    assert
      "post graphs preserve per-node pair metadata through the wire projection"
      ( let rows = [("meta-zero", p0), ("meta-one", p1)]
            graph = fromPosts [fmap (meta,) p | (meta, p) <- rows]
            project p = let (meta, payload) = post p in (meta, p {post = payload})
         in (map project . toPosts <$> graph) == Right rows
      ),
    assert
      "post graphs canonicalise relations: duplicate recipients/edges collapse and sort ascending"
      ( let p = Post ["a"] ["b", "a", "b"] 0 [2, 1, 2] "body" :: Post Natural [] String String
            expected = Post ["a"] ["a", "b"] 0 [1, 2] "body" :: Post Natural [] String String
         in (toPosts <$> fromPosts [p]) == Right [expected]
      ),
    assert
      "enumFunctions cardinality is |codomain|^|domain|, including one empty-domain function and 0^0 = 1"
      ( length (enumFunctions ([] :: [Int]) [True, False]) == 1
          && length (enumFunctions ([] :: [Int]) ([] :: [Int])) == 1
          && length (enumFunctions [False, True] ([] :: [Int])) == 0
          && length (enumFunctions [()] [True, False]) == 2
          && length (enumFunctions [False, True] [False, True]) == 4
      ),
    assert
      "pair function enumerators follow the empty-domain cardinality (0 -> 1)"
      ( length (pairBoolFns ([] :: [Int])) == 1
          && length (pairDoubleFns ([] :: [Int])) == 1
          && length (pairBoolFns "a") == 2
          && length (pairBoolFns "ac") == 16
          && length (pairDoubleFns "ac") == 16
      ),
    assert "emptyGraph has empty fields, toPosts [], nextStamp 0, and fromPosts [] round trips" emptyGraphOk,
    assert "PostGraph stores and projects an Int stamp through the generic parameter" genericStampOk
  ]

postTopic :: Verbosity -> IO [Bool]
postTopic verbosity = do
  when (verbosity == Axioms) $ putStrLn "Postal oracles: posts, ancestry, delivery, replies, and graphs"
  mapM (checkAxiom verbosity) postAxioms
