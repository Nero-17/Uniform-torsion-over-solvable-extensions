import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem normalizationLowerNative58 {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} (d : ℕ) (j : MvPolynomial (Fin n) K →ₐ[K] A)
    (hj : Function.Injective j) (W : Submodule K A) [FiniteDimensional K W]
    (mem : ∀ e : Fin n → Fin (d+1),
      j (monomial (Finsupp.equivFunOnFinite.symm (fun i => (e i).val)) 1) ∈ W) :
    (d+1)^n ≤ Module.finrank K ↥W := by
  classical
  let v := fun e : Fin n → Fin (d+1) =>
    Finsupp.equivFunOnFinite.symm (fun i => (e i).val)
  have hv : Function.Injective v := by
    intro e f h
    have he := Finsupp.equivFunOnFinite.symm.injective h
    funext i
    exact Fin.ext (congrFun he i)
  let F : ((Fin n → Fin (d+1)) → K) →ₗ[K] W :=
    { toFun := fun c => ∑ e, c e • (⟨j (monomial (v e) 1),mem e⟩ : W)
      map_add' := by intro a b; simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := by intro a b; simp [Finset.smul_sum,mul_smul] }
  have value (c : (Fin n → Fin (d+1)) → K) :
      (F c).val = j (∑ e, c e • monomial (v e) 1) := by
    simp [F,Submodule.coe_sum]
  have inj : Function.Injective F := by
    intro a b h
    have eq := congrArg Subtype.val h
    rw [value,value] at eq
    have pol := hj eq
    funext e
    have he := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff (v e)) pol
    simpa [coeff_sum,coeff_monomial,hv.eq_iff] using he
  have h := LinearMap.finrank_le_finrank_of_injective (f := F) inj
  simpa [Module.finrank_pi,Fintype.card_fun] using h

theorem normalizationUpperNative58 {K A V ι : Type*}
    [Field K] [CommRing A] [Algebra K A] [Fintype ι]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (u : ι → A) (φ : V →ₗ[K] A) (W : Submodule K A)
    (hw : ∀ w : W, ∃ v : ι → V, ∑ i, u i * φ (v i) = w.val) :
    Module.finrank K ↥W ≤ Fintype.card ι * Module.finrank K V := by
  classical
  let f : (ι → V) →ₗ[K] A :=
    { toFun := fun v => ∑ i, u i * φ (v i)
      map_add' := by intro v w; simp [mul_add,Finset.sum_add_distrib]
      map_smul' := by intro c v; simp [mul_smul_comm,Finset.smul_sum] }
  have hle : W ≤ LinearMap.range f := by
    intro w hw'
    obtain ⟨v,hv⟩ := hw ⟨w,hw'⟩
    exact ⟨v,hv⟩
  calc
    Module.finrank K ↥W ≤ Module.finrank K ↥(LinearMap.range f) := Submodule.finrank_mono hle
    _ ≤ Module.finrank K (ι → V) := LinearMap.finrank_range_le f
    _ = Fintype.card ι * Module.finrank K V := by rw [Module.finrank_pi_fintype]; simp

#print axioms normalizationUpperNative58
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

