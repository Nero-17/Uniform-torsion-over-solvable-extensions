import ExactTrial
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GeometricFamily
noncomputable section
variable {K : Type} [Field K] [NumberField K] [DecidableEq K] {T B : Scheme.{0}}
def ExactAnswer (t : T ⟶ Spec (CommRingCat.of K)) (ref : primeSolverReference)
    (P : Set T → Prop) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra K R)
    (j : Spec (CommRingCat.of R) ⟶ T) (_ : IsOpenImmersion j)
    (r : ChartReceipt K R (instrument ref).code (instrument ref).solver),
    j ≫ t = Spec.map (CommRingCat.ofHom (algebraMap K R)) ∧
    P (exactCurveCut j (evaluateRing r.α (List.ofFn r.x) r.out.2) r.sectionValue)

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxSize 1800 in
theorem validatedCurve {K : Type} [Field K] [NumberField K] [DecidableEq K] {T : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K)) {I : Type} [Fintype I] (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)] (empty : emptyLogReference t) (ref : primeSolverReference) (citations : SchemeCitations) (dim : topologicalKrullDim T = 1) (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = 1) (ext : NormalizedExtension) :
    ExactAnswer t ref (fun Z => IsClosed Z ∧ genericPoint T ∉ Z ∧
      ∀ y : Spec (CommRingCat.of K) ⟶ T, y ≫ t = 𝟙 _ → y (IsLocalRing.closedPoint K) ∈ Z) := by
  classical
  have : Countable K := Function.Injective.countable (NumberField.integralBasis K).repr.injective
  let _ : Encodable K := Encodable.ofCountable _
  let B₀ := NumberField.RingOfIntegers.basis K
  let b := B₀.reindex (Fintype.equivFin _)
  let e := (Fintype.equivFin I).symm
  let machine := instrument ref
  obtain ⟨J,fin,U,a,_,_,_,can,h⟩ := canonical_atlas_general t g (dim := 1) (by simpa using general) empty
  letI := Fintype.ofFinite (live g)
  let d := (Fintype.equivFin (live g)).symm
  obtain ⟨R,ring,dom,algebra,j,imm,base,⟨receipt⟩⟩ := precise_live_equation t g e d b a.line can.1 machine.solver
    (machine.canonical t g a.line can empty _) machine.code machine.implements
    (scheme_references citations) (dim := 1) (by decide) (by simpa using dim) h ext
  exact ⟨R,ring,dom,algebra,j,imm,receipt,base,
    exact_curve_cut t j base _ _ receipt.cut_ne receipt.section_ne receipt.zero⟩

def Covered [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K)) (ref : primeSolverReference) :=
  ExactAnswer t ref (fun Z => IsClosed Z ∧ genericPoint T ∉ Z ∧
    ∀ y : Spec (CommRingCat.of K) ⟶ T, y ≫ t = 𝟙 _ → y (IsLocalRing.closedPoint K) ∈ Z)

theorem exactCount [IsIntegral T] {t : T ⟶ Spec (CommRingCat.of K)} [IsProper t]
    {ref : primeSolverReference} (s : B ⟶ Spec (CommRingCat.of K))
    (dim : topologicalKrullDim T = 1) (answer : Covered t ref) :
    ExactAnswer t ref (fun Z => Z.Finite ∧ Degree.familyBound (wholeCurveProduct t s) Z.ncard) := by
  obtain ⟨R,ring,dom,algebra,j,imm,r,base,cl,miss,cover⟩ := answer
  exact ⟨R,ring,dom,algebra,j,imm,r,base,
    curve_closed_finite t dim _ cl ⟨_,miss⟩,
    whole_curve_product_bound t s dim _ cl ⟨_,miss⟩ cover le_rfl⟩
#print axioms validatedCurve
#print axioms exactCount
end
end Q473Plus.Effect.Payload
