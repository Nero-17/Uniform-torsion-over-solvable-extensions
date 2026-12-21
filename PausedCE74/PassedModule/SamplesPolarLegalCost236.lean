import SamplesPolarLegal235

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily GeometricFamily.Ranked
open GeometricFamily.Ranked.ChildTags Q473Plus.Effect.Machine

theorem polarLegalCost236 {K : Type} [Field K] {d : Ranked K} {N m : ℕ}
    (s : Stage d N) {b : Spec (CommRingCat.of K) ⟶ d.family.B}
    (e : Fin m ≃ d.family.points b) (cost : Option (Fin N) → ℕ)
    (build : cost none < m → ∀ k ≤ N, (∀ j : Fin N, j.val < k → cost (some j) < m) →
      ∃ v : Fin k → d.family.points b, d.family.powers.good s.V e.toEmbedding
        (List.ofFn (fun a => (e.symm (v a)).val)).reverse)
    (k : ℕ) (hk : k ≤ N)
    (decode : ∀ f : Fin k → ℕ, (∀ a, f a < m) →
      ∃! v : Fin k → d.family.points b,
        (List.ofFn (fun a => (e.symm (v a)).val)).reverse = (List.ofFn f).reverse)
    (words : ∀ f : Fin k → ℕ, (∀ a, f a < m) →
      ¬ d.family.powers.good s.V e.toEmbedding (List.ofFn f).reverse) :
    Nat.card (d.family.points b) = m ∧
      m ≤ max (cost none)
        ((Finset.univ.filter (fun j : Fin N => j.val < k)).sup (fun j => cost (some j))) := by
  refine ⟨by rw [Nat.card_congr e.symm]; simp,?_⟩
  apply le_of_not_gt
  intro above
  have early : ∀ j : Fin N, j.val < k → cost (some j) < m := by
    intro j hj
    have mem : j ∈ Finset.univ.filter (fun i : Fin N => i.val < k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    exact lt_of_le_of_lt (Finset.le_sup (f := fun i : Fin N => cost (some i)) mem)
      (lt_of_le_of_lt (le_max_right _ _) above)
  obtain ⟨v,hv⟩ := build (lt_of_le_of_lt (le_max_left _ _) above) k hk early
  exact (polarLegal235 s e k decode).2.mp words v hv

#print axioms polarLegalCost236
end Q473Plus.Effect.Payload
