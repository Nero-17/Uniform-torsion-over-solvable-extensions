import Q473.Division.FullFive
import Q473.PrimeBridge.FiniteAction
import Q473.Variety.Exact
import Q473.Variety.FieldStatements
import Q473.Variety.Open

/-! Full mod-five image excludes nonzero five-torsion over the solvable closure. -/

noncomputable section
namespace Q473.Division

open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

/-- Use the two coordinates of an elliptic curve at the first division level. -/
def ellipticFiveCoordinates (hd : A.dim = 1)
    (e : ↥(division A.Points 5) ≃+ (Fin (2 * A.dim) → ZMod 5)) :
    killedBy A.Points 5 1 ≃+ (Fin 2 → ZMod (5 ^ 1)) := by
  rw [hd] at e
  exact e

variable (hd : A.dim = 1)
    (e : ↥(division A.Points 5) ≃+ (Fin (2 * A.dim) → ZMod 5))

/-- The matrix representation of the canonical Galois action on geometric five-torsion. -/
def modFiveRepresentation :
    Field.absoluteGaloisGroup K →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 5) :=
  let ρ : Field.absoluteGaloisGroup K →* Matrix (Fin 2) (Fin 2) (ZMod 5) :=
    { toFun := finiteMatrix (ellipticFiveCoordinates A hd e)
      map_one' := finiteMatrix_one (Γ := Field.absoluteGaloisGroup K)
        (ellipticFiveCoordinates A hd e)
      map_mul' := finiteMatrix_mul (ellipticFiveCoordinates A hd e) }
  ρ.toHomUnits

theorem fieldPoint_eq_zero_of_full_five
    (hfull : Function.Surjective (modFiveRepresentation A hd e))
    (x : A.fieldPoints (solvableClosure K)) (hx : (5 : ℕ) • x = 0) : x = 0 := by
  let y : killedBy A.Points 5 1 := ⟨A.toGeometric (solvableClosure K) x, by
    change (5 : ℕ) • A.toGeometric (solvableClosure K) x = 0
    rw [← map_nsmul, hx, map_zero]⟩
  have ht : y.val ∈ torsionOver A (solvableClosure K) :=
    (A.toGeometric_mem_torsionOver_iff _ x).mpr ⟨5, by decide, hx⟩
  obtain ⟨h, hfix⟩ := solvable_fixes_point A y.val (A.point_stabilizer_isOpen y.val) ht
  have hz : ellipticFiveCoordinates A hd e y = 0 := by
    apply eq_zero_of_fixed_by_derived_full_five (modFiveRepresentation A hd e) hfull h
    intro σ hσ
    exact finiteMatrix_apply (ellipticFiveCoordinates A hd e) σ y y (hfix σ hσ)
  have hy : y = 0 := (ellipticFiveCoordinates A hd e).injective
    (hz.trans (map_zero (ellipticFiveCoordinates A hd e)).symm)
  apply A.toGeometric_injective (solvableClosure K)
  rw [map_zero]
  exact congrArg Subtype.val hy

/-- Complex uniformisation supplies the coordinates used to test full image. -/
theorem fieldPoint_eq_zero_of_full_five_of_torus
    (ι : AlgebraicClosure K →+* ℂ)
    (t : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))
    (hfull : Function.Surjective
      (modFiveRepresentation A hd (A.divisionEquiv ι t 5 (by decide))))
    (x : A.fieldPoints (solvableClosure K)) (hx : (5 : ℕ) • x = 0) : x = 0 :=
  fieldPoint_eq_zero_of_full_five A hd (A.divisionEquiv ι t 5 (by decide)) hfull x hx

end Q473.Division
