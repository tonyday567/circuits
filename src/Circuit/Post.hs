{-# LANGUAGE GeneralizedNewtypeDeriving #-}
{-# LANGUAGE StandaloneDeriving #-}

-- | Stamped posts with independent authorship, explicit routes, and claimed
-- provenance. A stamp names a committed occurrence. Provenance may be partial;
-- routing invokes no default audience.
module Circuit.Post
  ( Stamp (..),
    Stamped (..),
    Addressed (..),
    Edged,
    PostF (..),
    Post,
    mkPost,
    replyTo,
    deliversTo,
  )
where

import Control.Applicative (Alternative (empty))
import Data.Bifunctor (Bifunctor (..))
import Numeric.Natural (Natural)

-- $setup
-- >>> import Circuit.Post

-- | Absolute post identity, allocated by the commit boundary.
newtype Stamp = Stamp Natural
  deriving newtype (Eq, Ord, Show, Read, Enum, Num, Real, Integral)

-- | A value annotated with an occurrence stamp. Payload mapping leaves the
-- annotation untouched.
--
-- >>> let s = Stamped 42 "hello"
-- >>> stamp (fmap reverse s)
-- 42
-- >>> stamped (fmap reverse s)
-- "olleh"
data Stamped s a = Stamped
  { stamp :: s,
    stamped :: a
  }
  deriving (Eq, Ord, Show, Functor, Foldable, Traversable)

instance Bifunctor Stamped where
  bimap f g (Stamped s a) = Stamped (f s) (g a)

-- | Independent sources and destinations. The container selects whether
-- addressing is zero-or-more, zero-or-one, or exactly one.
data Addressed f name = Addressed
  { from :: f name,
    to :: f name
  }
  deriving (Eq, Ord, Show)

-- | Claimed provenance. The unused 'from' side is empty.
type Edged f = Addressed f Stamp

-- | The unstamped post product.
data PostF f name p = PostF
  { addressed :: Addressed f name,
    edged :: Edged f,
    post :: p
  }
  deriving (Functor)

deriving instance (Eq (f name), Eq (f Stamp), Eq p) => Eq (PostF f name p)

deriving instance (Ord (f name), Ord (f Stamp), Ord p) => Ord (PostF f name p)

deriving instance (Show (f name), Show (f Stamp), Show p) => Show (PostF f name p)

-- | One stamped post. Empty authorship supplies no reply address. Empty
-- routing supplies no destination. Empty provenance claims no causal parents.
type Post f name p = Stamped Stamp (PostF f name p)

-- | A fresh post without claimed provenance.
--
-- >>> let p = mkPost 0 ["alice"] ["bob"] "hi" :: Post [] String String
-- >>> let body = stamped p
-- >>> (stamp p, from (addressed body), to (addressed body), to (edged body), post body)
-- (0,["alice"],["bob"],[],"hi")
mkPost :: (Alternative f) => Stamp -> f name -> f name -> p -> Post f name p
mkPost identity authors routes payload =
  Stamped identity (PostF (Addressed authors routes) (Addressed empty empty) payload)

-- | Reply to a parent post. The audience is the parent's authors and routes,
-- excluding every author of the reply.
--
-- >>> let p = mkPost 0 ["alice"] ["bob", "carol"] () :: Post [] String ()
-- >>> let r = replyTo 1 ["bob"] p ()
-- >>> let body = stamped r
-- >>> (stamp r, from (addressed body), to (addressed body), to (edged body))
-- (1,["bob"],["alice","carol"],[0])
replyTo :: (Eq name) => Stamp -> [name] -> Post [] name a -> p -> Post [] name p
replyTo newStamp authors parent payload =
  Stamped
    newStamp
    ( PostF
        (Addressed authors (filter (`notElem` authors) (from parentAddress <> to parentAddress)))
        (Addressed empty [stamp parent])
        payload
    )
  where
    parentAddress = addressed (stamped parent)

-- | Deliver when the explicit routes intersect the subscriptions.
--
-- Empty routes deliver nowhere. There is no null, discard, or broadcast
-- sentinel in this predicate; wire compatibility conventions belong to codecs.
deliversTo :: (Eq name, Foldable f) => Post f name p -> [name] -> Bool
deliversTo p subs = any (`elem` to (addressed (stamped p))) subs
