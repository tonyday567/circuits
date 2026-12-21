{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE FlexibleInstances #-}

-- | Neutral token-stream observation and construction interfaces.
--
-- These interfaces are independent of 'Circuit.Channel.Channel' and its
-- runners. They serve parsers, logs, inboxes, and other token containers.
--
-- Scope: this is a small experimental module. Built-in instances are the
-- list 'Cons' / 'Snoc' and the list / 'Stream' 'Uncons' instances; clients
-- supply their own instances for ByteString, Text, and arrays (circuits-parser
-- and circuits-mat). There are deliberately no functional dependencies:
-- circuits-parser has two 'Uncons' instances for the same container with
-- different token types (for example @Char@ and @Word8@), which a fundep
-- would reject.
--
-- The package keeps @these@ as a dependency (alongside @containers@):
-- @Data.These@ appears in public signatures across several modules and in
-- client code, so a private @These@ would break type identity without
-- removing a non-base dependency. 'These' is re-exported here for the
-- token-stream clients.
module Circuit.Uncons
  ( These (..),
    Stream (..),
    Uncons (..),
    Cons (..),
    Snoc (..),
  )
where

import Data.These (These (..))

-- $setup
-- >>> import Circuit.Uncons
-- >>> import Data.These (These (..))

-- | A coinductive stream with no empty or final observation.
--
-- >>> let nats :: Int -> Stream Int; nats n = Stream n (nats (n + 1))
-- >>> case (uncons (nats 0) :: These Int (Stream Int)) of These x (Stream y _) -> (x, y)
-- (0,1)
data Stream a = Stream a (Stream a)

instance Uncons [a] a where
  uncons [] = That []
  uncons (x : xs) = These x xs

instance Uncons (Stream a) a where
  uncons (Stream x xs) = These x xs

instance Cons [a] a where
  cons = (:)
  consNil = []

instance Snoc [a] a where
  snoc xs x = xs ++ [x]
  snocNil = []

-- | Stream coalgebra with explicit boundary.
--
-- @This x@ announces the final element when the representation exposes that
-- boundary. Lists use @These x xs@ for every nonempty input, leaving exhaustion
-- to the next observation rather than demanding the tail early. Construction
-- and emptiness belong to 'Cons' or 'Snoc', not to observation.
--
-- >>> uncons ([] :: [Int]) :: These Int [Int]
-- That []
-- >>> uncons ([1] :: [Int]) :: These Int [Int]
-- These 1 []
-- >>> uncons ([1,2,3] :: [Int]) :: These Int [Int]
-- These 1 [2,3]
class Uncons f s where
  uncons :: f -> These s f

-- | Stream algebra: construct a stream by prepending one token on the left.
--
-- This is the construction dual of 'Uncons'. Together they let code move back
-- and forth between tokens and streams using the same coalgebra.
class Cons f s where
  -- | Prepend one token to the left of a stream.
  cons :: s -> f -> f

  -- | The empty stream.
  consNil :: f

-- | Stream algebra: construct a stream by appending one token on the right.
--
-- This is the right-handed dual of 'Uncons'.
class Snoc f s where
  -- | Append one token to the right of a stream.
  snoc :: f -> s -> f

  -- | The empty stream.
  snocNil :: f
