import HilbertOrbitCheck

namespace Q473Plus.Effect.Payload
open Atlas

theorem hilbertSeedStable {K L R : Type} [Field K] [Field L] [Algebra K L]
    {n : ℕ} (c : R → K) (one : R) (solve : Query R Empty → Bool)
    (correct : ∀ a, solve a = true ↔ Query.holds c a (Empty.elim : Empty → L))
    (valid : Query R (Fin n)) (orbit : Query R (Fin n ⊕ Fin n)) (D : PresentationCode R n)
    (ok : Query.checkOrbit solve one valid orbit D = true)
    (x : Fin D.1 → L) (z t : Fin n → L)
    (hz : Joint.relation D.2.2.2 c z x)
    (ht : Query.holds c orbit (Sum.elim z t)) :
    Joint.relation D.2.2.2 c t x := by
  have check := (Query.orbitSentence_spec c one valid orbit D (Empty.elim : Empty → L)).mp
    ((correct _).mp ok)
  exact check.transport _ _ _ hz ht

end Q473Plus.Effect.Payload
