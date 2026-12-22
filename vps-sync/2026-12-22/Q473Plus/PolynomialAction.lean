import Mathlib
namespace Q473Plus
open MvPolynomial
noncomputable section
variable {G R : Type} [Group G] [CommRing R] [Algebra ℚ R] (σ : G →* (R ≃ₐ[ℚ] R))
local notation "Poly" => MvPolynomial G R

def polynomialEnd (g : G) : Poly →ₐ[ℚ] Poly := by
  let a : R →+* Poly := C.comp (σ g).toAlgHom.toRingHom
  let e : Poly →+* Poly := eval₂Hom a (fun t : G => X (t*g⁻¹))
  refine { e with commutes' := ?_ }
  intro q
  change e (algebraMap ℚ Poly q) = algebraMap ℚ Poly q
  rw [IsScalarTower.algebraMap_apply ℚ R Poly]
  change eval₂Hom a (fun t : G => X (t*g⁻¹)) (C (algebraMap ℚ R q)) = C (algebraMap ℚ R q)
  rw [eval₂Hom_C]
  change C (σ g (algebraMap ℚ R q)) = _
  rw [(σ g).commutes]

theorem polynomialEnd_C (g : G) (r : R) :
    polynomialEnd σ g (C r) = C (σ g r) := by
  change eval₂Hom (C.comp (σ g).toAlgHom.toRingHom) (fun t : G => X (t*g⁻¹)) (C r) = _
  rw [eval₂Hom_C]
  rfl

theorem polynomialEnd_X (g t : G) :
    polynomialEnd σ g (X t) = X (t*g⁻¹) := by
  change eval₂Hom (C.comp (σ g).toAlgHom.toRingHom) (fun t : G => X (t*g⁻¹)) (X t) = _
  simp

theorem polynomialEnd_one : polynomialEnd σ 1 = AlgHom.id ℚ Poly := by
  apply AlgHom.toRingHom_injective
  apply MvPolynomial.ringHom_ext
  · intro r
    change polynomialEnd σ 1 (C r) = C r
    rw [polynomialEnd_C,map_one]
    rfl
  · intro t
    change polynomialEnd σ 1 (X t) = X t
    rw [polynomialEnd_X,inv_one,mul_one]

theorem polynomialEnd_mul (g h : G) :
    polynomialEnd σ (g*h) = (polynomialEnd σ g).comp (polynomialEnd σ h) := by
  apply AlgHom.toRingHom_injective
  apply MvPolynomial.ringHom_ext
  · intro r
    change polynomialEnd σ (g*h) (C r) = polynomialEnd σ g (polynomialEnd σ h (C r))
    rw [polynomialEnd_C,polynomialEnd_C,polynomialEnd_C,map_mul]
    rfl
  · intro t
    change polynomialEnd σ (g*h) (X t) = polynomialEnd σ g (polynomialEnd σ h (X t))
    rw [polynomialEnd_X,polynomialEnd_X,polynomialEnd_X,mul_inv_rev,mul_assoc]

def polynomialAction : G →* (Poly ≃ₐ[ℚ] Poly) where
  toFun g := AlgEquiv.ofAlgHom (polynomialEnd σ g) (polynomialEnd σ g⁻¹)
    (by rw [← polynomialEnd_mul, mul_inv_cancel, polynomialEnd_one])
    (by rw [← polynomialEnd_mul, inv_mul_cancel, polynomialEnd_one])
  map_one' := by
    apply AlgEquiv.ext
    intro x
    change polynomialEnd σ 1 x = x
    rw [polynomialEnd_one]
    rfl
  map_mul' g h := by
    apply AlgEquiv.ext
    intro x
    change polynomialEnd σ (g*h) x = polynomialEnd σ g (polynomialEnd σ h x)
    rw [polynomialEnd_mul]
    rfl

theorem polynomialAction_X (g t : G) :
    polynomialAction σ g (X t) = X (t*g⁻¹) := polynomialEnd_X σ g t

theorem polynomialAction_C (g : G) (r : R) :
    polynomialAction σ g (C r) = C (σ g r) := polynomialEnd_C σ g r
end
end Q473Plus

