import Mathlib
open Module
namespace Q473Plus.Cad
noncomputable def volume_generic_sum
    {d : ℕ} {Good A : Type*}
    [AddCommGroup Good] [Module ℂ Good]
    [AddCommGroup A] [Module ℂ A]
    (mul : Fin d → Good →ₗ[ℂ] A) :
    (Fin d → Good) →ₗ[ℂ] A where
  toFun x := ∑ i, mul i (x i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum]

theorem volume_generic_kernel_lower
    {d : ℕ} {G R A K M : Type*}
    [AddCommGroup G] [Module ℂ G] [FiniteDimensional ℂ G]
    [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [Field K] [AddCommGroup M] [Module K M] [Module ℂ M]
    (t : G →ₗ[ℂ] R)
    (coeff : G → K) (hc : Function.Injective coeff) (zero : coeff 0 = 0)
    (generic : A →ₗ[ℂ] M)
    (s : Fin d → M) (hs : LinearIndependent K s)
    (mul : Fin d → LinearMap.ker t →ₗ[ℂ] A)
    (compat : ∀ i x, generic (mul i x) = coeff x.val • s i) :
    ∃ lo : ℕ, d * lo ≤ finrank ℂ A ∧ finrank ℂ G ≤ lo + finrank ℂ R := by
  have inj : Function.Injective (volume_generic_sum mul) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have he := congrArg generic (LinearMap.mem_ker.mp hx)
    change generic (∑ i, mul i (x i)) = generic 0 at he
    have h : ∑ i, coeff (x i).val • s i = 0 := by
      simpa only [map_sum, compat, map_zero] using he
    change x = 0
    funext i
    apply Subtype.ext
    apply hc
    change coeff (x i).val = coeff 0
    rw [zero]
    exact Fintype.linearIndependent_iff.mp hs (fun j => coeff (x j).val) h i
  refine ⟨finrank ℂ (LinearMap.ker t), ?_, ?_⟩
  · simpa [Module.finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective inj
  · have h := t.finrank_range_add_finrank_ker
    have hr := (LinearMap.range t).finrank_le
    omega
#print axioms volume_generic_kernel_lower
end Q473Plus.Cad
