import Q473Plus.Effect.SpanNormalized
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {l r : ℕ}

private theorem transport_span (S T : (Fin r → Ω) → Prop)
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (move : ∀ v, S v → T (f v))
    (pass : ∀ h : Fin r → Ω, h ≠ 0 → ∃ v, S v ∧ ∑ i, h i * v i ≠ 0) :
    ∀ h : Fin r → Ω, h ≠ 0 → ∃ v, T v ∧ ∑ i, h i * v i ≠ 0 := by
  intro h hn
  let L : (Fin r → Ω) →ₗ[Ω] Ω :=
    ∑ i, h i • (LinearMap.proj i : (Fin r → Ω) →ₗ[Ω] Ω)
  have ev (v : Fin r → Ω) : L v = ∑ i, h i * v i := by
    simp [L, LinearMap.sum_apply]
  let w := fun i : Fin r => L (f (Pi.single i 1))
  have eq (v : Fin r → Ω) : ∑ i, w i * v i = L (f v) := by
    have decomp : ∑ i, v i • (Pi.single i 1 : Fin r → Ω) = v := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [← decomp]
    simp only [map_sum, map_smul, smul_eq_mul, w, mul_comm]
  have hw : w ≠ 0 := by
    intro hz
    apply hn
    ext i
    have e := eq (f.symm (Pi.single i 1))
    rw [hz, f.apply_symm_apply, ev] at e
    simpa [Pi.single_apply] using e.symm
  obtain ⟨v,hv,ne⟩ := pass w hw
  exact ⟨f v,move v hv,by rwa [← ev, ← eq]⟩

theorem spanTest_transform (c : R → k) (one : R)
    (a : Fin l → Formula (R ⊕ I) (Fin r)) (x y : I → Ω)
    (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (move : ∀ v : Fin r → Ω,
      (∀ i, aeval (f v) ((a i).poly (familyCoeff c y)) = 0) ↔
      (∀ i, aeval v ((a i).poly (familyCoeff c x)) = 0)) :
    holds c (spanTest one a) x ↔ holds c (spanTest one a) y := by
  rw [spanTest_spec, spanTest_spec]
  constructor
  · exact transport_span _ _ f (fun v => (move v).mpr)
  · intro pass
    refine transport_span _ _ f.symm ?_ pass
    intro v hv
    exact (move (f.symm v)).mp (by simpa using hv)
end Q473Plus.Effect.Atlas.Query

