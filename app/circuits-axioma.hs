module Main (main) where

import Axioma.BiK (biKTopic)
import Axioma.BimonoidNet (bimonoidNetTopic)
import Axioma.Category (categoryTopic)
import Axioma.Effect (effectTopic)
import Axioma.Hyper (hyperTopic)
import Axioma.Linear (linearTopic)
import Axioma.Machine (machineTopic)
import Axioma.Poles (polesTopic)
import Axioma.Poly (polyTopic)
import Axioma.Post (postTopic)
import Axioma.Pullback (pullbackTopic)
import Axioma.SemiTensor (semiTensorTopic)
import Axioma.Shared (sharedTopic)
import Axioma.Span (spanTopic)
import Axioma.Syntax (syntaxTopic)
import Axioma.These (theseTopic)
import Axioma.Traced (tracedTopic)
import Circuit.Axioma.Test (Topics, runAxioma)

topics :: Topics
topics =
  [ ("bik", "BiK oracles: biaction category laws, the strength spend, and the Either bridge", biKTopic),
    ("bimonoidnet", "Bimonoid net oracles: fan-in shape cannot change a bimonoid net's result", bimonoidNetTopic),
    ("category", "Category, comonad, and FunctionLike oracles", categoryTopic),
    ("effect", "Effectful K IO and FreeTrace (,) (K IO) oracles", effectTopic),
    ("hyper", "Hyper oracles: initial-syntax to final-encoding triangles", hyperTopic),
    ("linear", "Linear oracles: Par, distributors, internal hom, and exponentials", linearTopic),
    ("machine", "Machine oracles", machineTopic),
    ("poles", "Poles oracles: memoryless channels and bodyAsStep", polesTopic),
    ("poly", "Poly oracles: Morphism category, composition product, cells, and prisms", polyTopic),
    ("post", "Postal oracles: ancestry, delivery, logs, inboxes, and receipts", postTopic),
    ("pullback", "Pullback oracles: chain rule under feedback for cotangent nets", pullbackTopic),
    ("shared", "Shared-medium scheduling, centrality, and Channel These oracles", sharedTopic),
    ("semitensor", "SemiTensor oracles: Const, the forgetful semigroupoidal tensor", semiTensorTopic),
    ("span", "Finite-span equipment oracles", spanTopic),
    ("syntax", "Syntax oracles: free-layer beta, eta, and run/bind coherence", syntaxTopic),
    ("these", "These oracles: hand-written instances vs the derived (,) + Either reference", theseTopic),
    ("traced", "Traced oracles: base structural laws and their composite spends", tracedTopic)
  ]

main :: IO ()
main = runAxioma "circuits" topics
