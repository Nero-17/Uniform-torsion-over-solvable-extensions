import TowerVol24Growth
open Module
namespace Q473Plus.Cad

theorem tower_vol24_rank
    {D K W H R Sec : Type} [Fintype D] [Field K] [Field W]
    [Algebra K W] [Algebra ℂ W]
    [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    [AddCommGroup R] [Module ℂ R] [FiniteDimensional ℂ R]
    [AddCommGroup Sec] [Module ℂ Sec] [FiniteDimensional ℂ Sec]
    (b : D → W) (ind : LinearIndependent K b)
    [Algebra ℂ K] (base : H →ₗ[ℂ] K) (inj : Function.Injective base)
    (t : H →ₗ[ℂ] R) (generic : Sec →ₗ[ℂ] W)
    (lift : D → (LinearMap.ker t) →ₗ[ℂ] Sec)
    (clear : ∀ i u, generic (lift i u) = base u.val • b i) :
    Fintype.card D * finrank ℂ H ≤
      finrank ℂ Sec + Fintype.card D * finrank ℂ R := by
  classical
  let combine : (D → LinearMap.ker t) →ₗ[ℂ] Sec :=
    ∑ i : D, (lift i).comp (LinearMap.proj i)
  have hi : Function.Injective combine := by
    apply (injective_iff_map_eq_zero combine).2
    intro u hu
    have hsum : ∑ i : D, base (u i).val • b i = 0 := by
      have h := congrArg generic hu
      simpa only [combine, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, map_sum, clear, map_zero] using h
    have hz := Fintype.linearIndependent_iff.mp ind (fun i => base (u i).val) hsum
    funext i
    apply Subtype.ext
    apply inj
    exact (hz i).trans (map_zero base).symm
  have hd : Fintype.card D * finrank ℂ (LinearMap.ker t) ≤ finrank ℂ Sec := by
    simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] using LinearMap.finrank_le_finrank_of_injective hi
  calc
    _ = Fintype.card D * finrank ℂ (LinearMap.ker t) +
        Fintype.card D * finrank ℂ (LinearMap.range t) := by
      rw [← Nat.mul_add, Nat.add_comm, t.finrank_range_add_finrank_ker]
    _ ≤ _ := Nat.add_le_add hd (Nat.mul_le_mul_left _ (Submodule.finrank_le _))

#print axioms tower_vol24_rank
end Q473Plus.Cad
