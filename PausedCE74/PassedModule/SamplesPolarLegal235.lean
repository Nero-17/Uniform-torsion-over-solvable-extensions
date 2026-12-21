import SamplesPolarDecode230

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily GeometricFamily.Ranked
open GeometricFamily.Ranked.ChildTags Q473Plus.Effect.Machine

theorem polarLegal235 {K : Type} [Field K] {d : Ranked K} {N m : ℕ}
    (s : Stage d N) {b : Spec (CommRingCat.of K) ⟶ d.family.B}
    (e : Fin m ≃ d.family.points b) (k : ℕ)
    (decode : ∀ f : Fin k → ℕ, (∀ a, f a < m) →
      ∃! v : Fin k → d.family.points b,
        (List.ofFn (fun a => (e.symm (v a)).val)).reverse = (List.ofFn f).reverse) :
    let legal := ∀ f : Fin k → ℕ, (∀ a, f a < m) →
      ¬ d.family.powers.good s.V e.toEmbedding (List.ofFn f).reverse
    ((∀ z : Spec (CommRingCat.of K) ⟶ d.family.powers.W k,
      z ≫ d.family.powers.q k = b → z (IsLocalRing.closedPoint K) ∉ s.V k) → legal) ∧
    (legal ↔ ∀ v : Fin k → d.family.points b,
      ¬ d.family.powers.good s.V e.toEmbedding
        (List.ofFn (fun a => (e.symm (v a)).val)).reverse) := by
  intro legal
  constructor
  · intro cut f _ good
    obtain ⟨ok,hitV⟩ := good
    let xs := (List.ofFn f).reverse
    have len : xs.length = k := by simp [xs]
    have localCut : ∀ z : Spec (CommRingCat.of K) ⟶ d.family.powers.W xs.length,
        z ≫ d.family.powers.q xs.length = b → z (IsLocalRing.closedPoint K) ∉ s.V xs.length := by
      rw [len]
      exact cut
    exact localCut (d.family.powers.tuple e.toEmbedding xs ok).val
      (d.family.powers.tuple e.toEmbedding xs ok).property hitV
  · constructor
    · intro words v
      exact words (fun a => (e.symm (v a)).val) (fun a => (e.symm (v a)).isLt)
    · intro samples f hf
      obtain ⟨v,eq,_⟩ := decode f hf
      rw [← eq]
      exact samples v

#print axioms polarLegal235
end Q473Plus.Effect.Payload
