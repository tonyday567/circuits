module Main (main) where

import Axioma.BiK (biKTopic)
import Axioma.BimonoidNet (bimonoidNetTopic)
import Axioma.Category (categoryTopic)
import Axioma.Effect (effectTopic)
import Axioma.Hyper (hyperTopic)
import Axioma.Lens (lensTopic)
import Axioma.Linear (linearTopic)
import Axioma.Machine (machineTopic)
import Axioma.Poles (polesTopic)
import Axioma.Post (postTopic)
import Axioma.SemiTensor (semiTensorTopic)
import Axioma.Shared (sharedTopic)
import Axioma.Syntax (syntaxTopic)
import Axioma.These (theseTopic)
import Axioma.Traced (tracedTopic)
import Axioma.Uncons (unconsTopic)
import Axioma.Uniform (uniformTopic)
import Circuit.Axioma.Test (Topics, runAxioma)

topics :: Topics
topics =
  [ ("bik", "BiK oracles: biaction category laws, the strength spend, and the Either bridge", biKTopic),
    ("bimonoidnet", "Bimonoid net oracles: fan-in shape cannot change a bimonoid net's result", bimonoidNetTopic),
    ("category", "Category, comonad, and FunctionLike oracles", categoryTopic),
    ("effect", "Effectful K IO and FreeTrace (,) (K IO) oracles", effectTopic),
    ("hyper", "Hyper oracles: initial-syntax to final-encoding triangles", hyperTopic),
    ("lens", "Lens oracles: function-corner lens helpers, laws, and orientation witness", lensTopic),
    ("linear", "Linear oracles: Par, distributors, internal hom, and exponentials", linearTopic),
    ("machine", "Machine and channel oracles: runners, Step/Knot seam, Lens/Body observations, and effects", machineTopic),
    ("poles", "Poles oracles: memoryless channels and bodyAsStep", polesTopic),
    ("post", "Postal oracles: posts, ancestry, delivery, replies, and graphs", postTopic),
    ("shared", "Shared-medium scheduling, centrality, and Channel These oracles", sharedTopic),
    ("semitensor", "SemiTensor oracles: Const, the forgetful semigroupoidal tensor", semiTensorTopic),
    ("syntax", "Syntax oracles: free-layer beta, eta, and run/bind coherence", syntaxTopic),
    ("these", "These oracles: hand-written instances vs the derived (,) + Either reference", theseTopic),
    ("traced", "Traced oracles: base structural laws and their composite spends", tracedTopic),
    ("uniform", "Uniform oracles: Eval functor behaviour (Pos/Dir/Dirichlet are type-level definitions)", uniformTopic),
    ("uncons", "Uncons oracles: observation boundaries, stream coalgebras, and list Cons/Snoc", unconsTopic)
  ]

main :: IO ()
main = runAxioma "circuits" topics
