import Mathlib

noncomputable section
namespace Q473Plus.Cad
open Polynomial

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A point of the simple algebra is determined by its root coordinate. -/
def rootCoordinateEquiv (f : K[X]) :
    (AdjoinRoot f →ₐ[K] L) ≃ {x : L // aeval x f = 0} where
  toFun φ := ⟨φ (AdjoinRoot.root f), AdjoinRoot.aeval_algHom_eq_zero f φ⟩
  invFun x := AdjoinRoot.liftAlgHom f (Algebra.ofId K L) x.val x.property
  left_inv φ := by
    apply AdjoinRoot.algHom_ext
    simp
  right_inv x := by
    apply Subtype.ext
    exact AdjoinRoot.liftAlgHom_root f (Algebra.ofId K L) x.val x.property

theorem rootCoordinateEquiv_natural {M : Type*} [Field M] [Algebra K M]
    (f : K[X]) (φ : AdjoinRoot f →ₐ[K] L) (σ : L →ₐ[K] M) :
    (rootCoordinateEquiv f (σ.comp φ)).val =
      σ (rootCoordinateEquiv f φ).val := rfl

/-- Evaluate every coordinate of an extension-valued tuple at the same root. -/
theorem tupleAtRoot {ι : Type*} (f : K[X]) (p : ι → K[X])
    (φ : AdjoinRoot f →ₐ[K] L) (i : ι) :
    φ (aeval (AdjoinRoot.root f) (p i)) =
      aeval (rootCoordinateEquiv f φ).val (p i) := by
  change _ = aeval (φ (AdjoinRoot.root f)) (p i)
  rw [Polynomial.aeval_algHom_apply]

theorem equationsAtRoot {ι J : Type*} (f : K[X]) (p : ι → K[X])
    (φ : AdjoinRoot f →ₐ[K] L) (q : J → MvPolynomial ι K) :
    (∀ j, MvPolynomial.aeval (fun i => aeval (rootCoordinateEquiv f φ).val (p i))
      (q j) = 0) ↔
    (∀ j, φ (MvPolynomial.aeval (fun i => aeval (AdjoinRoot.root f) (p i))
      (q j)) = 0) := by
  have h : (MvPolynomial.aeval (fun i => aeval (rootCoordinateEquiv f φ).val (p i)) :
      MvPolynomial ι K →ₐ[K] L) =
      φ.comp (MvPolynomial.aeval (fun i => aeval (AdjoinRoot.root f) (p i))) := by
    ext i
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply, tupleAtRoot]
  rw [h]
  rfl

def pointAtRootEquiv {ι J : Type*} (f : K[X]) (p : ι → K[X]) (q : J → MvPolynomial ι K) :
    {φ : AdjoinRoot f →ₐ[K] L // ∀ j, φ (MvPolynomial.aeval
      (fun i => aeval (AdjoinRoot.root f) (p i)) (q j)) = 0} ≃
    {x : {x : L // aeval x f = 0} // ∀ j, MvPolynomial.aeval
      (fun i => aeval x.val (p i)) (q j) = 0} :=
  (rootCoordinateEquiv f).subtypeEquiv (fun φ => (equationsAtRoot f p φ q).symm)

end Q473Plus.Cad
