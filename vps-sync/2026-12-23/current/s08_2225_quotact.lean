import Mathlib

namespace Q473.Cyclic2225

open LieAlgebra

variable {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

theorem kills_span (I : LieIdeal K L) (v : V)
    (hv : ∀ x ∈ I, ⁅x, v⁆ = 0) (w : ↥(LieSubmodule.lieSpan K L ({v} : Set V))) :
    ∀ x ∈ I, ⁅x, w.val⁆ = 0 := by
  refine LieSubmodule.lieSpan_induction K L
    (p := fun (y : V) _ => ∀ x ∈ I, ⁅x, y⁆ = 0) ?_ ?_ ?_ ?_ ?_ w.property
  · intro y hy
    change y = v at hy
    subst y
    exact hv
  · intro x _
    exact lie_zero x
  · intro a b _ _ ha hb x hx
    rw [lie_add, ha x hx, hb x hx, add_zero]
  · intro a b _ hb x hx
    rw [lie_smul, hb x hx, smul_zero]
  · intro y b _ hb x hx
    rw [leibniz_lie, hb _ (lie_mem_left K L I x y hx), hb x hx, lie_zero, add_zero]

attribute [local instance 100] LieRing.ofAssociativeRing
theorem derived_quotient_action (K L : Type*) [Field K] [LieRing L] [LieAlgebra K L]
    {M : Type*} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (N : ℕ) (v : M) (hv : ∀ x ∈ derivedSeries K L N, ⁅x, v⁆ = 0) :
    let C := LieSubmodule.lieSpan K L ({v} : Set M)
    let I := derivedSeries K L N
    ∃ B : (L ⧸ I) →ₗ[K] Module.End K C,
      (∀ x : L, B (I.mkQ x) = LieModule.toEnd K L C x) ∧
      ∀ a b : L ⧸ I, ∀ w : C, B ⁅a, b⁆ w = B a (B b w) - B b (B a w) := by
  intro C I
  let A : L →ₗ[K] Module.End K C := (LieModule.toEnd K L C).toLinearMap
  have h : I.toSubmodule ≤ LinearMap.ker A := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    exact kills_span I v hv w x hx
  let B : (L ⧸ I) →ₗ[K] Module.End K C := I.toSubmodule.liftQ A h
  have pull (x : L) : B (I.mkQ x) = A x := rfl
  refine ⟨B, pull, ?_⟩
  intro a b w
  obtain ⟨x, rfl⟩ := I.surjective_mkQ a
  obtain ⟨y, rfl⟩ := I.surjective_mkQ b
  rw [← I.mkQ.map_lie x y, pull, pull, pull]
  change ⁅⁅x, y⁆, w⁆ = ⁅x, ⁅y, w⁆⁆ - ⁅y, ⁅x, w⁆⁆
  exact eq_sub_of_add_eq (leibniz_lie x y w).symm

end Q473.Cyclic2225
#print axioms Q473.Cyclic2225.derived_quotient_action
