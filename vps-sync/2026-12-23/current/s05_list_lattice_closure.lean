import Mathlib

namespace Q473.ListLattice
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {n : ℕ}
  (w : Module.Basis (Fin n) ℚ V) (μ : V →ₗ[ℚ] V →ₗ[ℚ] V)

noncomputable abbrev L := Submodule.span ℤ (Set.range w)

theorem basis_mem (i : Fin n) : w i ∈ L w :=
  Submodule.subset_span (Set.mem_range_self i)

theorem mem_iff (x : V) :
    x ∈ L w ↔ ∀ k, ∃ z : ℤ, w.repr x k = (z : ℚ) := by
  constructor
  · intro hx k
    change ∃ z : ℤ, w.coord k x = (z : ℚ)
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      change ∃ z : ℤ, w.repr (w i) k = (z : ℚ)
      by_cases hi : i = k
      · subst i
        exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Ne.symm hi]⟩
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨s, hs⟩ := ha
      obtain ⟨t, ht⟩ := hb
      exact ⟨s+t, by rw [map_add, hs, ht, Int.cast_add]⟩
    | smul a y _ hy =>
      obtain ⟨s, hs⟩ := hy
      exact ⟨a*s, by rw [map_zsmul, hs, zsmul_eq_mul, Int.cast_mul]⟩
  · intro h
    rw [← w.sum_repr x]
    apply Submodule.sum_mem
    intro k _
    obtain ⟨z, hz⟩ := h k
    rw [hz, Int.cast_smul_eq_zsmul]
    exact (L w).smul_mem z (basis_mem w k)

theorem closure_iff :
    (∀ x ∈ L w, ∀ y ∈ L w, μ x y ∈ L w) ↔
    (∀ i j k, ∃ z : ℤ, w.repr (μ (w i) (w j)) k = (z : ℚ)) := by
  constructor
  · intro h i j
    exact (mem_iff w _).mp (h _ (basis_mem w i) _ (basis_mem w j))
  · intro h x hx y hy
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      induction hy using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨j, rfl⟩ := hb
        exact (mem_iff w _).mpr (h i j)
      | zero => rw [map_zero]; exact (L w).zero_mem
      | add a b _ _ ha hb => rw [map_add]; exact (L w).add_mem ha hb
      | smul a b _ hb => rw [map_zsmul]; exact (L w).smul_mem a hb
    | zero => rw [map_zero]; exact (L w).zero_mem
    | add a b _ _ ha hb =>
      rw [map_add, LinearMap.add_apply]
      exact (L w).add_mem ha hb
    | smul a b _ hb =>
      rw [map_zsmul, LinearMap.smul_apply]
      exact (L w).smul_mem a hb

theorem restrict_product
    (h : ∀ i j k, ∃ z : ℤ, w.repr (μ (w i) (w j)) k = (z : ℚ)) :
    ∃ m : L w → L w → L w, ∀ x y, (m x y : V) = μ x y :=
  ⟨fun x y => ⟨μ x y, (closure_iff w μ).mpr h x x.property y y.property⟩,
    fun _ _ => rfl⟩

end Q473.ListLattice
