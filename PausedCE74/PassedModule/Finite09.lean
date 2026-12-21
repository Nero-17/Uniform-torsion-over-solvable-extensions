import ChartGenerators

namespace Cartier473

open scoped Pointwise
variable {A : Type*} [CommRing A]

theorem homogeneous_finite09 [IsNoetherianRing A] (K : Ideal A)
    (homogeneous : A → Prop)
    (split : ∀ x ∈ K, ∃ d : Finset A,
      (∀ y ∈ d, y ∈ K ∧ homogeneous y) ∧ x ∈ Ideal.span (↑d : Set A)) :
    ∃ g : Finset A, Ideal.span (↑g : Set A) = K ∧ ∀ y ∈ g, homogeneous y := by
  classical
  obtain ⟨s, hs⟩ := K.fg_of_isNoetherianRing
  have parts : ∀ x : ↥s, ∃ d : Finset A,
      (∀ y ∈ d, y ∈ K ∧ homogeneous y) ∧ x.val ∈ Ideal.span (↑d : Set A) := by
    intro x
    apply split
    rw [← hs]
    exact Ideal.subset_span x.property
  choose d hd using parts
  refine ⟨Finset.univ.biUnion d, ?_, ?_⟩
  · apply le_antisymm
    · apply Ideal.span_le.mpr
      intro y hy
      obtain ⟨x, _, hxy⟩ := Finset.mem_biUnion.mp hy
      exact ((hd x).1 y hxy).1
    · have inc : ∀ x : ↥s, Ideal.span (↑(d x) : Set A) ≤
          Ideal.span (↑(Finset.univ.biUnion d) : Set A) := by
        intro x
        apply Ideal.span_le.mpr
        intro z hz
        exact Ideal.subset_span (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, hz⟩)
      rw [← hs]
      exact Ideal.span_le.mpr (fun y hy => inc ⟨y, hy⟩ (hd ⟨y, hy⟩).2)
  · intro y hy
    obtain ⟨x, _, hxy⟩ := Finset.mem_biUnion.mp hy
    exact ((hd x).1 y hxy).2

theorem products_span09 [DecidableEq A] (g : Finset A) (n : ℕ) :
    Ideal.span (↑(g ^ n) : Set A) = Ideal.span (↑g : Set A) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Finset.coe_mul, ← Ideal.span_mul_span, ih, pow_succ]

theorem finite09 [DecidableEq A] (K J H : Ideal A) (N : ℕ)
    (g t : Finset A) (hg : Ideal.span (↑g : Set A) = K)
    (ht : Ideal.span (↑t : Set A) = H) :
    K ^ (2 * N) ⊔ J = H ⊔ J ↔
      (∀ x ∈ g ^ (2 * N), x ∈ H ⊔ J) ∧
      (∀ y ∈ t, y ∈ K ^ (2 * N) ⊔ J) := by
  exact chart_power_sup_iff_generators J K H (2 * N) (g ^ (2 * N)) t
    (by rw [products_span09, hg]) ht

end Cartier473
