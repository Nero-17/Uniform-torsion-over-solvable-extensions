import Q473HilbertThreeFibrePair

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags

theorem HilbertMarkedGeometry.threeProjectiveRead473
    {K L : Type} [Field K] [Field L] [IsAlgClosed L] [Algebra K L] [DecidableEq L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n m : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertMarkedGeometry (L := L) H u U p families r valid orbit D)
    (y : markedPoints q L) (labels : Fin (m+m) ≃ w.M) :
    letI := w.ag
    ∀ (first second : torsionPoints 3 (w.A y) ≃+ (Fin (m+m) → ZMod 3))
      (ζ : L), IsPrimitiveRoot ζ 3 →
    ∀ (samples : List (ThreeFrameSample473 m L))
      (pair : torsionPoints 3 (w.A y) →+ torsionPoints 3 (w.A y) →+ ZMod 3),
    (∀ t : Fin samples.length, ∀ i j, (samples.get t).commutator i j =
      (ζ ^ (pair (first.symm ((samples.get t).left i))
        (first.symm ((samples.get t).left j))).val)^2) →
    threeFrameSamplesCheck473 first second ζ samples = true →
    ∀ t : Fin samples.length,
    (∀ i, ∃ a b : L, a ≠ 0 ∧
      a • w.coords y (second.symm ((samples.get t).right i)).val =
      b • w.coords y (w.mark y (labels i))) →
    ∃ e : (Fin (m+m) → ZMod 3) ≃+ torsionPoints 3 (w.A y),
      (∀ k, (e (Pi.single (labels.symm k) 1)).val = w.mark y k) ∧
      ∀ x z, pair (e x) (e z) =
        ∑ i, x i * (∑ j, z j * symplecticEntry 3 i j) := by
  letI := w.ag
  intro first second ζ primitive samples pair lifts hit t projective
  obtain ⟨same, _, _⟩ :=
    threeFrameSamplesRead473 first second ζ primitive samples pair lifts hit t
  have marks : ∀ i, (first.symm ((samples.get t).left i)).val = w.mark y (labels i) := by
    intro i
    rw [same i]
    obtain ⟨a, b, ha, eq⟩ := projective i
    exact w.separates y _ _ a b ha eq
  obtain ⟨e, basis, form⟩ := HilbertMarkedGeometry.threeFibrePair473
    H u U p families r valid orbit D w y labels first second ζ primitive samples pair lifts hit t marks
  refine ⟨e, ?_, form⟩
  intro k
  simpa only [labels.apply_symm_apply] using basis (labels.symm k)

#print axioms HilbertMarkedGeometry.threeProjectiveRead473
end Q473Plus.Effect.Payload
