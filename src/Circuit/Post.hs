{-# LANGUAGE GeneralizedNewtypeDeriving #-}

-- | Stamped posts with independent authorship, explicit routes, and claimed
-- provenance. A stamp names a committed occurrence. Provenance may be partial;
-- routing invokes no default audience.
module Circuit.Post
  ( Stamp (..),
    Post (..),
    mkPost,
    replyTo,
    deliversTo,
  )
where

import Numeric.Natural (Natural)

-- $setup
-- >>> import Circuit.Post

-- | Absolute post identity, allocated by the commit boundary.
newtype Stamp = Stamp Natural
  deriving newtype (Eq, Ord, Show, Read, Enum, Num, Real, Integral)

-- | One stamped entry. Empty authorship supplies no reply address. Empty
-- routing supplies no destination. Empty provenance claims no causal parents.
--
-- >>> let p = mkPost 0 ["alice"] ["bob"] "hi" :: Post String String
-- >>> (stamp p, from p, to p, edge p, post p)
-- (0,["alice"],["bob"],[],"hi")
data Post name p = Post
  { stamp :: Stamp,
    from :: [name],
    to :: [name],
    edge :: [Stamp],
    post :: p
  }
  deriving (Show, Eq, Ord, Functor)

-- | A fresh post without claimed provenance.
mkPost :: Stamp -> [name] -> [name] -> p -> Post name p
mkPost stamp authors routes = Post stamp authors routes []

-- | Reply to a parent post. The audience is the parent's authors and routes,
-- excluding every author of the reply.
--
-- >>> let p = mkPost 0 ["alice"] ["bob", "carol"] () :: Post String ()
-- >>> let r = replyTo 1 ["bob"] p ()
-- >>> (stamp r, from r, to r, edge r)
-- (1,["bob"],["alice","carol"],[0])
replyTo :: (Eq name) => Stamp -> [name] -> Post name a -> p -> Post name p
replyTo newStamp authors parent =
  Post
    newStamp
    authors
    (filter (`notElem` authors) (from parent <> to parent))
    [stamp parent]

-- | Deliver when the explicit routes intersect the subscriptions.
--
-- An empty route list delivers nowhere. There is no null, discard, or broadcast
-- sentinel in this predicate; wire compatibility conventions belong to codecs.
deliversTo :: (Eq name) => Post name p -> [name] -> Bool
deliversTo p subs = any (`elem` to p) subs
