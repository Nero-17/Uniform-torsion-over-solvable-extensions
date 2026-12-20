import SearchPowerAtlas
import SearchAbsoluteCoeff
namespace Q473Plus.Effect.FiniteProof
open NumberField CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily
  Payload.GeometricFamily.Ranked.ChildTags Atlas
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 5000000
variable {K Ω : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (machine : UniformLogMachine)

theorem acceptedPowerAtlas (i : ℕ) (hi : absoluteAccept i = true) :
    letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp hi).2⟩
    letI := absoluteNumberField i hi
    let L := AdjoinRoot (absoluteRational i)
    ∀ [Algebra K L] [FiniteDimensional K L] (ι : L →ₐ[K] Ω)
      (_ : ∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of L)), emptyLogReference π),
      ∃ D : AtlasFieldDisc K Ω machine.solver,
        D.field = (absoluteRootCoeff i hi).val ∧ fieldShape D.field = true ∧
        D.z = (absolutePolynomial i).natDegree ∧
        (∃ e : D.L = L, cast e D.α = AdjoinRoot.root (absoluteRational i) ∧
          ∀ x : D.L, D.omegaL.algebraMap x = ι (cast e x)) ∧
        ∀ k : K, D.omegaL.algebraMap (D.extensions.algebraMap k) = algebraMap K Ω k := by
  classical
  letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp hi).2⟩
  letI := absoluteNumberField i hi
  let L := AdjoinRoot (absoluteRational i)
  dsimp only
  intro _ _ ι empty
  let α := AdjoinRoot.root (absoluteRational i)
  let code := Payload.encode α (absoluteRoot_generates i hi)
  have left : Function.LeftInverse (Payload.value α) (fun x => (code x).val) :=
    fun x => (code x).property
  letI : Countable L := left.injective.countable
  letI : Encodable L := Encodable.ofLeftInverse _ _ left
  obtain ⟨hit,degree,disc,_⟩ := acceptedRoot_cut i hi
  let A := powerNumberAtlas machine L ι α _ (absoluteRootCoeff i hi).property
    (relativePowerBasis K α (absoluteRoot_generates i hi)).basis
    (fun k => α ^ (k : ℕ)) (funext fun k =>
      (relativePowerBasis_apply K α (absoluteRoot_generates i hi) k).symm)
    degree (fun k : Fin (absolutePolynomial i).natDegree => α ^ k.val) hit disc empty
  exact ⟨A.val,A.property.1,A.property.2.1,rfl,A.property.2.2⟩

#print axioms acceptedPowerAtlas
end Q473Plus.Effect.FiniteProof
