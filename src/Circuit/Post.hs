-- | Posts with independent authorship, explicit routes, and claimed
-- provenance. Provenance may be partial; routing invokes no default audience.
module Circuit.Post
  ( Post (..),
    PendingPost,
    pendingPost,
    replyFrom,
    replyAll,
    deliversTo,
  )
where

-- $setup
-- >>> import Circuit.Post
-- >>> import Numeric.Natural (Natural)

-- | One post. Empty authorship supplies no reply address. Empty routing
-- supplies no destination. Empty provenance claims no causal parents.
data Post stamp f name post = Post
  { stamp :: stamp,
    from :: f name,
    to :: f name,
    edge :: f stamp,
    post :: post
  }
  deriving (Eq, Ord, Show, Functor)

-- | A post constructor awaiting its commit stamp. Authors, routes, claimed
-- parent edges, and payload are already fixed in the resulting 'Post'.
type PendingPost stamp f name p = stamp -> Post stamp f name p

-- | Construct a root post once its commit stamp is supplied. A root has no
-- claimed parent edges; use 'replyFrom' for one author-directed parent or
-- 'replyAll' for any foldable collection of parents.
--
-- >>> let p = pendingPost ["alice"] ["bob"] "hi" 0 :: Post Natural [] String String
-- >>> (stamp p, from p, to p, edge p, post p)
-- (0,["alice"],["bob"],[],"hi")
pendingPost :: (Monoid (f stamp)) => f name -> f name -> p -> PendingPost stamp f name p
pendingPost authors routes content identity = Post identity authors routes mempty content

-- | Reply to the parent authors and cite the parent stamp.
--
-- >>> let p = Post 0 ["alice"] ["bob", "carol"] [] () :: Post Natural [] String ()
-- >>> let r = replyFrom 1 ["bob"] p ()
-- >>> (stamp r, from r, to r, edge r)
-- (1,["bob"],["alice"],[0])
replyFrom :: stamp -> [name] -> Post stamp [] name oldPost -> post -> Post stamp [] name post
replyFrom identity authors (Post parent parentAuthors _ _ _) content = Post identity authors parentAuthors [parent] content

-- | Reply to every parent author and destination, excluding every author of
-- the reply, and cite every parent stamp. No parents gives an unaddressed root
-- reply.
--
-- >>> let p = Post 0 ["alice"] ["bob", "carol"] [] () :: Post Natural [] String ()
-- >>> let r = replyAll 1 ["bob"] [p] ()
-- >>> (stamp r, from r, to r, edge r)
-- (1,["bob"],["alice","carol"],[0])
replyAll :: (Eq name, Foldable f) => stamp -> [name] -> f (Post stamp [] name oldPost) -> post -> Post stamp [] name post
replyAll identity authors parents content =
  Post identity authors audience (foldMap (pure . stamp) parents) content
  where
    audience = filter (`notElem` authors) (foldMap (\p -> from p <> to p) parents)

-- | Whether any subscription occurs in the explicit routes.
--
-- Empty routes match no subscription. There is no null, discard, or broadcast
-- sentinel in this predicate; wire compatibility conventions belong to codecs.
deliversTo :: (Eq name, Foldable f) => Post stamp f name post -> [name] -> Bool
deliversTo p subs = any (`elem` to p) subs
