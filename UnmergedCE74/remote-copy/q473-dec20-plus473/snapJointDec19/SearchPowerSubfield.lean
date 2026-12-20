import SearchDiscSource
import SearchPowerAtlas
import SearchSchedule
namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query Cardinal
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 5500000
variable {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (solvers : primeSolverReference)
  (ι : AlgebraicClosure K →ₐ[K] Ω)
  (empty : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π)

noncomputable def powerSubfieldAtlas
    (L : {F : IntermediateField K (AlgebraicClosure K) // FiniteDimensional K F}) :
    AtlasFieldDisc K Ω (uniformLogMachine (uniformLogReference_of_prime solvers)).solver := by
  classical
  letI : FiniteDimensional K L.val := L.property
  letI : NumberField L.val := NumberField.of_module_finite K L.val
  let x := (Q473.integral_primitive_element L.val).choose
  have ha : IsIntegral ℤ x := (Q473.integral_primitive_element L.val).choose_spec.1
  have hx : IntermediateField.adjoin ℚ {x} = ⊤ :=
    (Q473.integral_primitive_element L.val).choose_spec.2
  let code := Payload.encode x hx
  have left : Function.LeftInverse (Payload.value x) (fun y => (code y).val) :=
    fun y => (code y).property
  letI : Countable L.val := left.injective.countable
  letI : Encodable L.val := Encodable.ofLeftInverse _ _ left
  let p := relativePowerBasis ℚ x hx
  have hp : IsIntegral ℤ p.gen := ha
  have ok := powerBasis_discBound p hp
  let f := Payload.fieldCode x hx _ rfl
  exact (powerNumberAtlas (uniformLogMachine (uniformLogReference_of_prime solvers))
    L.val (ι.comp L.val.val) x f.val f.property
    (relativePowerBasis K x hx).basis (fun k => x ^ (k : ℕ))
    (funext fun k => (relativePowerBasis_apply K x hx k).symm)
    p.finrank.symm (fun k : Fin p.dim => p.gen ^ k.val) ok.choose ok.choose_spec
    (empty L.val)).val

theorem powerSubfieldAtlas_dominates
    (L : {F : IntermediateField K (AlgebraicClosure K) // FiniteDimensional K F})
    (a : Ranked K) (n : ℕ) :
    (powerSubfieldAtlas solvers ι empty L).dominates a n ↔
      (subfieldAtlas solvers ι empty L).dominates a n := Iff.rfl

#print axioms powerSubfieldAtlas
#print axioms powerSubfieldAtlas_dominates
end Q473Plus.Effect.FiniteProof
