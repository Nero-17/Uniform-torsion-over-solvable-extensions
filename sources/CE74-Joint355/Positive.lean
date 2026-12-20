import ExactJoin
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GeometricFamily
noncomputable section
set_option maxHeartbeats 4400000 in
set_option synthInstance.maxSize 1800 in
theorem validatedPositive {K : Type} [Field K] [NumberField K] [DecidableEq K] {T : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K)) {I : Type} [Fintype I] (g : T ⟶ projective I) [IsProper t] [Smooth t] [IsClosedImmersion (prod.lift t g)] (empty : emptyLogReference t) (ref : primeSolverReference) (citations : SchemeCitations) {n : ℕ} (pos : 0 < n) (dim : topologicalKrullDim T = n) (general : ∃ D, fixedCanonical t D ∧ ratioDimension t D = n) (ext : NormalizedExtension) :
    ExactAnswer t ref (fun Z => IsClosed Z ∧ genericPoint T ∉ Z ∧
      ∀ y : Spec (CommRingCat.of K) ⟶ T, y ≫ t = 𝟙 _ → y (IsLocalRing.closedPoint K) ∈ Z) := by
  classical
  have : Countable K := Function.Injective.countable (NumberField.integralBasis K).repr.injective
  let _ : Encodable K := Encodable.ofCountable _
  let B₀ := NumberField.RingOfIntegers.basis K
  let b := B₀.reindex (Fintype.equivFin _)
  let e := (Fintype.equivFin I).symm
  let machine := instrument ref
  obtain ⟨J,fin,U,a,_,_,_,can,h⟩ := canonical_atlas_general t g (dim := n) (by simpa using general) empty
  letI := Fintype.ofFinite (live g)
  let d := (Fintype.equivFin (live g)).symm
  obtain ⟨R,ring,dom,algebra,j,imm,base,⟨receipt⟩⟩ := precise_live_equation t g e d b a.line can.1 machine.solver
    (machine.canonical t g a.line can empty _) machine.code machine.implements
    (scheme_references citations) (dim := n) pos dim h ext
  exact ⟨R,ring,dom,algebra,j,imm,receipt,base,
    exact_curve_cut t j base _ _ receipt.cut_ne receipt.section_ne receipt.zero⟩


theorem exact_union {R : Type} [CommRing R] {X : Scheme.{0}} (j : Spec (CommRingCat.of R) ⟶ X)
    [IsOpenImmersion j] (w s : R) :
    exactCurveCut j w s = (patchOpen j w)ᶜ ∪ (patchOpen j s)ᶜ := by
  unfold exactCurveCut patchOpen
  rw [PrimeSpectrum.basicOpen_mul]
  change (j '' ((PrimeSpectrum.basicOpen w : Set (PrimeSpectrum R)) ∩
    (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum R))))ᶜ = _
  rw [← Set.compl_inter]
  apply congrArg (fun U : Set X => Uᶜ)
  exact Set.image_inter (show Function.Injective (fun p : PrimeSpectrum R => j p) from
    j.isOpenEmbedding.injective)
#print axioms validatedPositive
#print axioms exact_union
end
end Q473Plus.Effect.Payload


