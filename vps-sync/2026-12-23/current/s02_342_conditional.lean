import Mathlib

namespace Q473.Derived342
open Filter Topology

variable {K V G : Type} [Field K] [AddCommGroup V] [Module K V]
  [TopologicalSpace V] [Group G] [TopologicalSpace G]

theorem bracket_closed (L : Submodule K V) (closed : IsClosed (L : Set V))
    (T : V → V → V) (br : V → V → V) (a : ℕ → K)
    (stable : ∀ x ∈ L, ∀ y ∈ L, T x y ∈ L)
    (series : ∀ x ∈ L, ∀ y ∈ L, Tendsto
      (fun n : ℕ => ∑ i ∈ Finset.range n,
        a i • ((fun z => T x z - z)^[i+1]) y) atTop (𝓝 (br x y))) :
    ∀ x ∈ L, ∀ y ∈ L, br x y ∈ L := by
  intro x hx y hy
  have it : ∀ i : ℕ, ((fun z => T x z - z)^[i]) y ∈ L := by
    intro i
    induction i with
    | zero => exact hy
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact L.sub_mem (stable x hx _ ih) ih
  apply closed.mem_of_tendsto (series x hx y hy)
  exact Eventually.of_forall fun n =>
    L.sum_mem fun i _ => L.smul_mem _ (it (i+1))

def word (p : G × G) : G := p.1 * p.2 * p.1⁻¹ * p.2⁻¹

/-- D is the span of brackets. The BCH remainder is a limit of
finite bracket sums, and the next closed derived layer spans L. -/
theorem perfect (L D : Submodule K V) (sub : D ≤ L)
    (closed : IsClosed (D : Set V)) (log : G → V) (cont : Continuous log)
    (q : V →ₗ[K] (V ⧸ D)) (ker : ∀ v, q v = 0 ↔ v ∈ D)
    (bch : ∀ x y, ∃ r : ℕ → V, (∀ n, r n ∈ D) ∧
      Tendsto r atTop (𝓝 (log (x * y) - (log x + log y))))
    (span : Submodule.span K (log '' closure
      (Set.range (fun l : List (G × G) => (l.map word).prod))) = L) :
    D = L := by
  have add : ∀ x y, q (log (x * y)) = q (log x) + q (log y) := by
    intro x y
    obtain ⟨r, hr, ht⟩ := bch x y
    have h := (ker _).mpr (closed.mem_of_tendsto ht (Eventually.of_forall hr))
    rwa [map_sub, map_add, sub_eq_zero] at h
  have one : q (log 1) = 0 := by
    have h := add 1 1
    rw [one_mul] at h
    exact add_left_cancel ((add_zero _).trans h).symm
  have inv : ∀ x, q (log x⁻¹) = -q (log x) := by
    intro x
    apply eq_neg_of_add_eq_zero_left
    rw [← add, inv_mul_cancel, one]
  apply le_antisymm sub
  rw [← span, Submodule.span_le]
  have h : closure (Set.range (fun l : List (G × G) => (l.map word).prod)) ⊆
      log ⁻¹' (D : Set V) := by
    apply closure_minimal _ (closed.preimage cont)
    rintro _ ⟨l, rfl⟩
    change log (l.map word).prod ∈ D
    rw [← ker]
    induction l with
    | nil => exact one
    | cons p l ih =>
      simp only [List.map_cons, List.prod_cons, add, ih, add_zero]
      unfold word
      rw [add, add, add, inv, inv]
      abel
  rintro _ ⟨x, hx, rfl⟩
  exact h hx

end Q473.Derived342
