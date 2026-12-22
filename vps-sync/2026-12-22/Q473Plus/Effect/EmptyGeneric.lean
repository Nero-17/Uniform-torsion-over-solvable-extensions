import Mathlib
open scoped TensorProduct
namespace Q473Plus.Effect.RelativeConstants
variable (A K S : Type) [CommRing A] [IsDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K] [CommRing S] [Algebra A S]

theorem spread_empty_generic (h : Subsingleton (S ⊗[A] K)) :
    ∃ a : A, a ≠ 0 ∧ algebraMap A S a = 0 ∧ ∀ (k : Type) [Field k] [Algebra A k],
      algebraMap A k a ≠ 0 → Subsingleton (k ⊗[A] S) ∧ ringKrullDim (k ⊗[A] S) = ⊥ := by
  have e : algebraMap S (S ⊗[A] K) 1 = algebraMap S (S ⊗[A] K) 0 := h.elim _ _
  obtain ⟨⟨b,hb⟩,he⟩ := (IsLocalization.eq_iff_exists
    (Algebra.algebraMapSubmonoid S (nonZeroDivisors A)) (S ⊗[A] K)).mp e
  obtain ⟨a,ha,rfl⟩ := hb
  have az : algebraMap A S a = 0 := by simpa using he
  refine ⟨a,nonZeroDivisors.ne_zero ha,az,?_⟩
  intro k _ _ hk
  have ht : algebraMap A (k ⊗[A] S) a = 0 := by
    rw [← (Algebra.TensorProduct.includeRight (R := A) (A := k) (B := S)).commutes, az, map_zero]
  have unit : IsUnit (algebraMap A (k ⊗[A] S) a) := by
    rw [IsScalarTower.algebraMap_apply A k (k ⊗[A] S)]
    exact (isUnit_iff_ne_zero.mpr hk).map _
  rw [ht] at unit
  have sub : Subsingleton (k ⊗[A] S) := by
    by_contra! hn
    exact unit.ne_zero rfl
  exact ⟨sub,ringKrullDim_eq_bot_of_subsingleton⟩
#print axioms spread_empty_generic
end Q473Plus.Effect.RelativeConstants
