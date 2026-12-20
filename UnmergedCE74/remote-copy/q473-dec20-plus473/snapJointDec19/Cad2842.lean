import TowerCad20General

namespace Q473Plus.Cad

theorem cad_regular_from_local_denominator
    (k : Type) {F : Type} [Field k] [Field F] [Algebra k F]
    {n m : ℕ} (ω : CadForm k F n m)
    (O : ValuationSubring F) (R : Subring F) (hR : R ≤ O.toSubring)
    (d : F) (hd : d ≠ 0) (hu : d⁻¹ ∈ O)
    (hs : d • ω ∈ Submodule.span R (Set.range (cadLocalTensor k R n m))) :
    ∃ (l : ℕ) (c : Fin l → F) (z : Fin l → Fin m → Fin n → F),
      (∀ j, c j ∈ O) ∧ (∀ j u i, z j u i ∈ O) ∧
      ω = ∑ j, c j • cadPure k (z j) := by
  obtain ⟨t,a,w,he⟩ := cad_span_range_sum (R := ↥R)
    (M := CadForm k F n m) (cadLocalTensor k R n m) (d • ω) hs
  obtain ⟨l,c,z,hc,hz,hw⟩ := cad_regular_at_valuation k (d • ω) O R
    (fun _ h => hR h) t a w he
  refine ⟨l, fun j => d⁻¹ * c j, z,
    fun j => O.toSubring.mul_mem hu (hc j), hz, ?_⟩
  have h := congrArg (fun v : CadForm k F n m => d⁻¹ • v) hw
  simpa only [Finset.smul_sum, ← mul_smul, inv_mul_cancel₀ hd, one_smul] using h

end Q473Plus.Cad
