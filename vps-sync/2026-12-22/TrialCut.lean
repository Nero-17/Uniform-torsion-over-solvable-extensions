import TrialTrace
import TrialProduct
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GeometricFamily
noncomputable section
def instrument (ref : primeSolverReference) : UniformLogMachine :=
  uniformLogMachine (uniformLogReference_of_prime ref)
def Answer {K : Type} [Field K] [NumberField K] {T : Scheme.{0}} [IsIntegral T]
    (t : T ⟶ Spec (CommRingCat.of K)) (ref : primeSolverReference) : Prop :=
  ∃ (_receipt : Receipt K (instrument ref).code (instrument ref).solver) (Z : Set T),
    IsClosed Z ∧ genericPoint T ∉ Z ∧
    ∀ y : Spec (CommRingCat.of K) ⟶ T, y ≫ t = 𝟙 _ → y (IsLocalRing.closedPoint K) ∈ Z

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxSize 1800 in
theorem trackedCurve {K : Type} [Field K] [NumberField K] {T : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K)) {I : Type} [Fintype I] (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)] (empty : emptyLogReference t) (ref : primeSolverReference) (citations : SchemeCitations) (dim : topologicalKrullDim T = 1) (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = 1) (ext : NormalizedExtension) : Answer t ref := by
  classical
  have : Countable K := Function.Injective.countable (NumberField.integralBasis K).repr.injective
  let _ : Encodable K := Encodable.ofCountable _
  let B := NumberField.RingOfIntegers.basis K
  let b := B.reindex (Fintype.equivFin _)
  let e := (Fintype.equivFin I).symm
  let machine := instrument ref
  obtain ⟨J,fin,U,a,_,_,_,can,h⟩ := canonical_atlas_general t g (dim := 1) (by simpa using general) empty
  letI := baseField t
  obtain ⟨receipt,m,C,nz,zero⟩ := tracked_homogeneous_equation t g e b a.line can.1 machine.solver
    (machine.canonical t g a.line can empty _) machine.code machine.implements
    (scheme_references citations) (dim := 1) (by decide) (by simpa using dim) h ext
  let i := (has_live g).some
  exact ⟨receipt, proper_cut t g e C i (nz i) zero⟩

theorem countAnswer {K : Type} [Field K] [NumberField K] {T B : Scheme.{0}} [IsIntegral T]
    {t : T ⟶ Spec (CommRingCat.of K)} [IsProper t] {ref : primeSolverReference}
    (s : B ⟶ Spec (CommRingCat.of K)) (dim : topologicalKrullDim T = 1)
    (answer : Answer t ref) :
    ∃ m, Degree.familyBound (wholeCurveProduct t s) m := by
  obtain ⟨receipt,Z,cl,miss,cover⟩ := answer
  exact ⟨Z.ncard, whole_curve_product_bound t s dim Z cl ⟨genericPoint T,miss⟩ cover le_rfl⟩
#print axioms trackedCurve
#print axioms countAnswer
end
end Q473Plus.Effect.Payload
