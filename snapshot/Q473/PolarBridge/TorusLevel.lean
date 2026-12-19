import Q473.PolarBridge.KernelLevel
import Q473.PolarBridge.SymplecticTorus

noncomputable section
namespace Q473.PolarBridge.PolarizedTorus

open Q473.Variety Q473.ModelBridge Q473.Fields

variable {K : Type} [Field K] [NumberField K] {B : AbelianVariety K}
  {Z : PolarizedSources B} (P : PolarizedTorus Z)
  (F : IntermediateField K (AlgebraicClosure K)) {u : ℕ}
  (hm : 0 < Z.X.dim) (hu : 1 < 3 ^ u) {ζ : AlgebraicClosure K}
  (hζ : IsPrimitiveRoot ζ (3 ^ u)) (hw : P.WeilEquivariance u ζ)

include hm hu hw in
theorem mem_levelField : ζ ∈ (P.torsion u).levelField F := by
  let : Fact (1 < 3 ^ u) := ⟨hu⟩
  obtain ⟨x, y, hxy⟩ := symplecticForm_one hm (ZMod (3 ^ u))
  refine (IntermediateField.mem_fixedField_iff _ _).mpr ?_
  intro σ hs
  have e := hw (restrictGal K ↥F (AlgebraicClosure K) σ) x y
  change σ (ζ ^ (symplecticForm Z.X.dim (ZMod (3 ^ u)) x y).val) =
    ζ ^ (symplecticForm Z.X.dim (ZMod (3 ^ u)) ((P.torsion u).relativeAction F σ x)
      ((P.torsion u).relativeAction F σ y)).val at e
  have ht : (P.torsion u).relativeAction F σ = 1 := MonoidHom.mem_ker.mp hs
  rw [ht] at e
  change σ (ζ ^ (symplecticForm Z.X.dim (ZMod (3 ^ u)) x y).val) =
    ζ ^ (symplecticForm Z.X.dim (ZMod (3 ^ u)) x y).val at e
  rw [hxy, ZMod.val_one, pow_one] at e
  exact e

omit [NumberField K] in
include hζ in
private theorem primitive_subfield (hz : ζ ∈ (P.torsion u).levelField F) :
    IsPrimitiveRoot (⟨ζ, hz⟩ : (P.torsion u).levelField F) (3 ^ u) := by
  constructor
  · exact Subtype.ext hζ.pow_eq_one
  · intro l hl
    exact hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)

/-- Construct all level data at all intermediate fields with the same
Betti basis, symplectic form and primitive root in the algebraic closure. -/
def levelSources (adj : Z.IntegralAdjoint) (jz : RightJZ ↥(fixedEndRing Z.X F))
    (hm : 0 < Z.X.dim) (hu : 1 < 3 ^ u) (hζ : IsPrimitiveRoot ζ (3 ^ u))
    (hw : P.WeilEquivariance u ζ) : LevelSources Z F u where
  L := (P.torsion u).levelField F
  finite := (P.torsion u).levelField_finite F (standardBasis Z.X.dim u)
  galois := (P.torsion u).levelField_galois F
  coordinates := (P.torsion u).coordinates F (standardBasis Z.X.dim u)
  subgroup := P.torsion u
  comparison := P.comparison u
  ζ := ⟨ζ, P.mem_levelField F hm hu hw⟩
  primitive := P.primitive_subfield F hζ (P.mem_levelField F hm hu hw)
  weil := symplecticForm Z.X.dim (ZMod (3 ^ u))
  adjoint := P.fixed_adjoint u adj F
  jz := jz

end Q473.PolarBridge.PolarizedTorus
end
