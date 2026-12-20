import Mathlib

namespace Q473

theorem ideal_kills_invariant_module
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (L I : Set (Module.End K V))
    (ideal : ∀ x ∈ L, ∀ y ∈ I, x * y - y * x ∈ I)
    (v : V) (hv : v ≠ 0) (kill : ∀ y ∈ I, y v = 0) :
    ∃ W : Submodule K V, v ∈ W ∧ W ≠ ⊥ ∧
      (∀ x ∈ L, ∀ w ∈ W, x w ∈ W) ∧
      (∀ y ∈ I, ∀ w ∈ W, y w = 0) := by
  let W : Submodule K V := ⨅ y : I, LinearMap.ker y.val
  have mem (w : V) : w ∈ W ↔ ∀ y ∈ I, y w = 0 := by
    simp only [W, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]
  have h : v ∈ W := (mem v).mpr kill
  refine ⟨W, h, ?_, ?_, fun y hy w hw => (mem w).mp hw y hy⟩
  · intro he
    rw [he] at h
    exact hv (by simpa using h)
  · intro x hx w hw
    apply (mem _).mpr
    intro y hy
    have eq := (mem w).mp hw _ (ideal x hx y hy)
    change x (y w) - y (x w) = 0 at eq
    rw [(mem w).mp hw y hy, map_zero] at eq
    exact (sub_eq_zero.mp eq).symm

end Q473
