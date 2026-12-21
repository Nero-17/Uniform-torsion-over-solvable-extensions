import SamplesPolarLegalCost236

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily GeometricFamily.Ranked
open GeometricFamily.Ranked.ChildTags Q473Plus.Effect.Machine

theorem polarLeastCut238 {K : Type} [Field K] {d : Ranked K} {N : ℕ}
    (s : Stage d N)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ d.family.powers.W N,
      z ≫ d.family.powers.q N ≫ d.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V N)
    {b : Spec (CommRingCat.of K) ⟶ d.family.B} (hb : d.family.valid b) :
    ∃ k ≤ N, (∀ z : Spec (CommRingCat.of K) ⟶ d.family.powers.W k,
        z ≫ d.family.powers.q k = b → z (IsLocalRing.closedPoint K) ∉ s.V k) ∧
      ∀ j < k, ∃ z : Spec (CommRingCat.of K) ⟶ d.family.powers.W j,
        z ≫ d.family.powers.q j = b ∧ z (IsLocalRing.closedPoint K) ∈ s.V j := by
  classical
  let cut := fun k => ∀ z : Spec (CommRingCat.of K) ⟶ d.family.powers.W k,
    z ≫ d.family.powers.q k = b → z (IsLocalRing.closedPoint K) ∉ s.V k
  have top : cut N := by
    intro z hz
    exact avoid z (by rw [← Category.assoc,hz,hb.1])
  have existsCut : ∃ k, cut k := ⟨N,top⟩
  refine ⟨Nat.find existsCut,Nat.find_min' existsCut top,Nat.find_spec existsCut,?_⟩
  intro j hj
  by_contra noHit
  exact Nat.find_min existsCut hj (fun z hz inV => noHit ⟨z,hz,inV⟩)

#print axioms polarLeastCut238
end Q473Plus.Effect.Payload
