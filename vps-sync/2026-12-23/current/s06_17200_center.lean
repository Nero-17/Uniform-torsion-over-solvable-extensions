import Mathlib

open scoped TensorProduct

namespace Q473.S06

open Algebra.FormallyEtale

theorem center_split (F K : Type*) [Field F] [NumberField F]
    [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ e : (K ⊗[ℚ] F) ≃ₐ[K] ((F →ₐ[ℚ] K) → K),
      ∀ (k : K) (f : F) (σ : F →ₐ[ℚ] K), e (k ⊗ₜ[ℚ] f) σ = k * σ f := by
  letI : Algebra.FormallyEtale ℚ F := of_isSeparable ℚ F
  let l := Algebra.TensorProduct.liftEquivRight ℚ K F K
  let t := l.trans (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum K (K ⊗[ℚ] F))
  refine ⟨(equivPiOfIsSepClosed K (K ⊗[ℚ] F)).trans
    (AlgEquiv.piCongrLeft K (fun _ ↦ K) t).symm, ?_⟩
  intro k f σ
  let p : PrimeSpectrum K := ⟨⊥, inferInstance⟩
  change equivPiOfIsSepClosed K (K ⊗[ℚ] F) (k ⊗ₜ[ℚ] f) (p.comap (l σ)) = _
  rw [equivPiOfIsSepClosed_comap, equivPiOfIsSepClosed_self_apply]
  rfl

end Q473.S06
