import Q473.Division.SimpleComplete
import Q473.ModelBridge.GeometricIsogeny
import Q473.ModelBridge.CMCoordinates

/-! The endomorphism order of a simple CM source over any algebraic
closure of a number field. -/

namespace Q473.Division
open Q473.Variety Q473.ModelBridge

theorem simpleCM_order_numberField (uniform : GeometricUniformisation)
    (F : Type) [Field F] [NumberField F] {L : Type} [Field L] [Algebra F L]
    [IsAlgClosure F L] {B : AbelianVariety L} (h : SimpleCM B) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι : ↥(simpleOrder B) →+* E),
      Module.finrank ℚ E = 2 * B.dim ∧ Function.Injective ι ∧
      ∀ x : E, ∃ n : ℕ, 0 < n ∧ ∃ r : simpleOrder B, ι r = (n : E) * x := by
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  let : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.trans ℚ F L
  let ι : L →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨T⟩ := uniform.tori ι
  obtain ⟨C⟩ := simpleCoordinates_of_tori T B h.1 (simpleQuasiInverse L)
  exact C.cm_numberField h

end Q473.Division
