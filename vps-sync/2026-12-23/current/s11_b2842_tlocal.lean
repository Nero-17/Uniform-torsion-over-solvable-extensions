import Mathlib

namespace Q473.TLocal2842

open TensorProduct PiTensorProduct
open scoped TensorProduct

noncomputable section

variable (A M : Type*) [CommRing A] [AddCommGroup M] [Module A M]

abbrev Power (m : ℕ) := PiTensorProduct A (fun _ : Fin m => M)

def splitLast (m : ℕ) : Power A M (m+1) ≃ₗ[A] (Power A M m ⊗[A] M) :=
  (PiTensorProduct.reindex A (fun _ : Fin (m+1) => M)
    (finSumFinEquiv (m := m) (n := 1)).symm) ≪≫ₗ
  (PiTensorProduct.tmulEquiv A M).symm ≪≫ₗ
  TensorProduct.congr (LinearEquiv.refl A (Power A M m))
    (PiTensorProduct.subsingletonEquiv (0 : Fin 1))

theorem splitLast_pure (m : ℕ) (x : Fin (m+1) → M) :
    splitLast A M m (tprod A x) =
      (tprod A (fun i : Fin m => x (finSumFinEquiv (m := m) (n := 1) (Sum.inl i) : Fin (m+1)))) ⊗ₜ[A]
        x (finSumFinEquiv (m := m) (n := 1) (Sum.inr (0 : Fin 1)) : Fin (m+1)) := by
  simp only [splitLast, LinearEquiv.trans_apply, reindex_tprod, Equiv.symm_symm,
    tmulEquiv_symm_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    subsingletonEquiv_apply_tprod]

variable (B : Type*) [CommRing B] [Algebra A B]

theorem baseChange (m : ℕ) :
    ∃ e : (B ⊗[A] Power A M m) ≃ₗ[B] Power B (B ⊗[A] M) m,
      ∀ x : Fin m → M, e (1 ⊗ₜ[A] tprod A x) =
        tprod B (fun i => (1 : B) ⊗ₜ[A] x i) := by
  induction m with
  | zero =>
    let u : Power A M 0 ≃ₗ[A] A := PiTensorProduct.isEmptyEquiv (Fin 0)
    let v : Power B (B ⊗[A] M) 0 ≃ₗ[B] B := PiTensorProduct.isEmptyEquiv (Fin 0)
    refine ⟨AlgebraTensorModule.congr (LinearEquiv.refl B B) u ≪≫ₗ
      AlgebraTensorModule.rid A B B ≪≫ₗ v.symm, ?_⟩
    intro x
    apply v.injective
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, u, v,
      isEmptyEquiv_apply_tprod, AlgebraTensorModule.rid_tmul, one_smul]
  | succ m ih =>
    obtain ⟨e, he⟩ := ih
    let v := splitLast B (B ⊗[A] M) m
    refine ⟨AlgebraTensorModule.congr (LinearEquiv.refl B B) (splitLast A M m) ≪≫ₗ
      AlgebraTensorModule.distribBaseChange A B (Power A M m) M ≪≫ₗ
      TensorProduct.congr e (LinearEquiv.refl B (B ⊗[A] M)) ≪≫ₗ v.symm, ?_⟩
    intro x
    apply v.injective
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, v, splitLast_pure,
      AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_tmul, he]

theorem atPrime (p : Ideal A) [p.IsPrime] (m : ℕ) :
    ∃ e : LocalizedModule p.primeCompl (Power A M m) ≃ₗ[Localization.AtPrime p]
        Power (Localization.AtPrime p) (LocalizedModule p.primeCompl M) m,
      ∀ x : Fin m → M, e (LocalizedModule.mk (tprod A x) 1) =
        tprod (Localization.AtPrime p) (fun i => LocalizedModule.mk (x i) (1 : p.primeCompl)) := by
  obtain ⟨e, he⟩ := baseChange A M (Localization p.primeCompl) m
  refine ⟨LocalizedModule.equivTensorProduct p.primeCompl (Power A M m) ≪≫ₗ e ≪≫ₗ
    PiTensorProduct.congr (fun _ : Fin m =>
      (LocalizedModule.equivTensorProduct p.primeCompl M).symm), ?_⟩
  intro x
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LocalizedModule.equivTensorProduct_apply_mk, Localization.mk_one_eq_algebraMap,
    map_one, he, PiTensorProduct.congr_tprod]
  simp only [LocalizedModule.equivTensorProduct_symm_apply_tmul_one]

end
end Q473.TLocal2842
