import Q473.Division.WeilFinite
import Q473.Division.WeilClosure

/-! Finite-level perfect duality over a number field yields the pairings
used by the fixed-field argument, using the same change of algebraic closure
on the points of both varieties and on the roots of unity. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge IntermediateField
namespace Q473.Division

variable {K : Type} [Field K] [NumberField K]
    (H : Subgroup (Field.absoluteGaloisGroup K))

def transportUnit : (AlgebraicClosure (fixedField H))ˣ →* (AlgebraicClosure K)ˣ :=
  Units.map (weilClosure H).toAlgHom.toRingHom.toMonoidHom

theorem transportUnit_ne_one {z : (AlgebraicClosure (fixedField H))ˣ} (hz : z ≠ 1) :
    transportUnit H z ≠ 1 := by
  intro h
  apply hz
  apply Units.ext
  apply (weilClosure H).injective
  rw [Units.val_one, map_one]
  exact congrArg Units.val h

variable {Y D : AbelianVariety (fixedField H)} {N : ℕ}

def fixedWeilLevel (e : FiniteWeilLevel Y D N) : WeilLevel H Y D N where
  value x z := transportUnit H (e.value (weilPoints H Y x) (weilPoints H D z))
  add_left x y z hx hy hz := by
    have hx' : N • weilPoints H Y x = 0 := by rw [← map_nsmul, hx, map_zero]
    have hy' : N • weilPoints H Y y = 0 := by rw [← map_nsmul, hy, map_zero]
    have hz' : N • weilPoints H D z = 0 := by rw [← map_nsmul, hz, map_zero]
    rw [map_add, e.value_add _ _ _ hx' hy' hz', map_mul]
  separate z hz hne := by
    have hz' : N • weilPoints H D z = 0 := by rw [← map_nsmul, hz, map_zero]
    have hne' : weilPoints H D z ≠ 0 := fun h =>
      hne ((weilPoints H D).injective (h.trans (map_zero _).symm))
    obtain ⟨x,hx,he⟩ := e.value_separate _ hz' hne'
    exact ⟨(weilPoints H Y).symm x, by rw [← map_nsmul, hx, map_zero], by
      rw [AddEquiv.apply_symm_apply]
      exact transportUnit_ne_one H he⟩
  natural s x z hx hz := by
    have hx' : N • weilPoints H Y x = 0 := by rw [← map_nsmul, hx, map_zero]
    have hz' : N • weilPoints H D z = 0 := by rw [← map_nsmul, hz, map_zero]
    rw [weilPoints_action, weilPoints_action]
    exact (congrArg (weilClosure H) (e.value_natural (weilAction H s) _ _ hx' hz')).trans
      (weilClosure_action H s _)

/-- Apply the two morphisms directly to the fixed-field test scheme.
Naturality gives equivariance without an additional Galois axiom. -/
def fixedPolarisedDuality (polar : GroundMap Y D) (back : GroundMap D Y)
    (d : ℕ) (hd : 0 < d) (h : back.comp polar = GroundMap.times Y d)
    (e : ∀ N : ℕ, 0 < N → Nonempty (FiniteWeilLevel Y D N)) :
    PolarisedDuality H Y where
  dual := D
  polar := polar.app (fixedGeometricSpec H)
  back := back.app (fixedGeometricSpec H)
  d := d
  positive := hd
  composite x := congrArg (fun g : GroundMap Y Y => g.app (fixedGeometricSpec H) x) h
  equivariant s x := polar.natural (fixedSpecAction H s) x
  weil N hN := fixedWeilLevel H (Classical.choice (e N hN))

theorem weilDualityOver_of_ground (K : Type) [Field K] [NumberField K]
    (h : FiniteWeilDuality) : WeilDualityOver K := by
  intro H _ hF Y hY
  let : NumberField (fixedField H) := NumberField.of_module_finite K (fixedField H)
  obtain ⟨D,polar,back,d,hd,hcomp,e⟩ := h (fixedField H) Y hY
  exact ⟨fixedPolarisedDuality H polar back d hd hcomp e⟩

end Q473.Division

