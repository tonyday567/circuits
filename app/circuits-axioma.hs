module Main (main) where

import Axioma.BiK (biKTopic)
import Axioma.BimonoidNet (bimonoidNetTopic)
import Axioma.Category (categoryTopic)
import Axioma.Effect (effectTopic)
import Axioma.Hyper (hyperTopic)
import Axioma.Knot (knotTopic)
import Axioma.Lens (lensTopic)
import Axioma.Linear (linearTopic)
import Axioma.Machine (machineTopic)
import Axioma.Poles (polesTopic)
import Axioma.Post (postTopic)
import Axioma.Run (Topic, runAxioma)
import Axioma.SemiTensor (semiTensorTopic)
import Axioma.Shared (sharedTopic)
import Axioma.Syntax (syntaxTopic)
import Axioma.These (theseTopic)
import Axioma.Traced (tracedTopic)
import Axioma.Uncons (unconsTopic)

topics :: [Topic]
topics =
  [ ("bik", "BiK oracles: biaction category laws, the strength spend, and the Either bridge", biKTopic),
    ("bimonoidnet", "Bimonoid net oracles: fan-in shape cannot change a bimonoid net's result", bimonoidNetTopic),
    ("category", "Category, comonad, and FunctionLike oracles", categoryTopic),
    ("effect", "Effectful K IO and FreeTrace (,) (K IO) oracles", effectTopic),
    ("hyper", "Hyper oracles: initial-syntax to final-encoding triangles", hyperTopic),
    ("knot", "Knot oracles: free strength, superposition, and the one-knot normal form", knotTopic),
    ("lens", "Lens oracles: function-corner lens helpers, laws, and orientation witness", lensTopic),
    ("linear", "Linear oracles: Par, distributors, internal hom, and exponentials", linearTopic),
    ("machine", "Machine and channel oracles: runners, Step/Knot seam, Lens/Body observations, factorisation corners, and effects", machineTopic),
    ("poles", "Poles oracles: memoryless channels and the fused step", polesTopic),
    ("post", "Postal oracles: posts, ancestry, delivery, replies, and graphs", postTopic),
    ("shared", "Shared-medium scheduling, centrality, and Channel These oracles", sharedTopic),
    ("semitensor", "SemiTensor oracles: Const, the forgetful semigroupoidal tensor", semiTensorTopic),
    ("syntax", "Syntax oracles: free-layer beta, eta, and run/bind coherence", syntaxTopic),
    ("these", "These oracles: hand-written instances vs the derived (,) + Either reference", theseTopic),
    ("traced", "Traced oracles: base structural laws and their runner agreements", tracedTopic),
    ("uncons", "Uncons oracles: observation boundaries, stream coalgebras, and list Cons/Snoc", unconsTopic)
  ]

main :: IO ()
main = runAxioma "circuits" topics
