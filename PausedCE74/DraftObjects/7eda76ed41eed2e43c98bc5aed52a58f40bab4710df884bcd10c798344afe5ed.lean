import Q473SamplesFamilyActual
import FiberStageAllPrefixes

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.family_actual_parsed_prefixes (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (verify : Option (Option (Fin n)) → Instruction (Option (Option (Fin n))) → ℕ → Bool)
    (safe : ∀ x u t, verify x u t = true → ∀ k, (s.actualLabels h x).family.occurs k →
      sampleCheck (fun j => (s.actualLabels h j).family.occurs) k u)
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode verify)) (some i, d))
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b) :
    k ≤ Finset.univ.sup (fun i =>
      (FiniteProof.bound (readPlans (parseCode verify)) (some i) (trees i)).val) ∧
    ((Finset.univ.sup (fun i : Fin n =>
      (FiniteProof.bound (readPlans (parseCode verify)) (some (some i)) (trees (some i))).val)) < k →
      ∀ xs : List ℕ, xs.length ≤ n → ¬ a.family.powers.good s.V points xs.reverse) := by
  constructor
  · exact s.family_actual_parsed h avoid verify safe trees k ⟨b, hb, ⟨points⟩⟩
  · intro large
    apply s.allActualPrefixesAvoid h points hb avoid
    intro i hi
    have child := checkedPlans (parseCode verify) (fun j => (s.actualLabels h j).family.occurs)
      (parse_local verify _ safe) (some (some i)) (trees (some i)) k hi
    exact (Nat.not_le_of_lt large) (child.trans
      (Finset.le_sup (f := fun j : Fin n =>
        (FiniteProof.bound (readPlans (parseCode verify)) (some (some j)) (trees (some j))).val)
        (Finset.mem_univ i)))

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
