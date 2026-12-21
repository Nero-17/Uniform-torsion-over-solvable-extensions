import Q473HilbertChartFirst
import Q473HilbertFirstEmbeddedClassification
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

open UniformBombieriLang.BirationalTypes
open GeometricFamily GeometricFamily.Ranked Degree GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000
theorem hilbertDecodedRun473 {K J : Type} [Field K] [NumberField K]
    [DecidableEq K] [Encodable K] [Algebra K ℂ] {n d : ℕ} [Encodable (J × Fin d → K)]
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ) (a : Fin d → K)
    (E U : List (EquationCode J)) (xs : List (J × Fin d → K))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin d → K) → PresentationCode K n)
    (hit : chartOrbitHit α table a E U xs valid orbit code
      (fieldDecision decideAtlas α field rep) = true)
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (Ucover : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (Ucover.f i ≫ p))
    (ambient : ℕ)
    (charts : ∀ x, runFieldChart α table d a E U [x] = true →
      Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
        (Empty.elim : Empty → ℂ) →
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Nonempty (HilbertEmbeddedCones (L := L) H u Ucover p families ambient valid orbit (code x))) :
    let test := fun ys => chartOrbitHit α table a E U ys valid orbit code
      (fieldDecision decideAtlas α field rep)
    ∃ i ≤ Encodable.encode xs, (∀ j < i, hilbertListTest473 test j = false) ∧
      ∃ ys : List (J × Fin d → K), (Encodable.decode i : Option (List (J × Fin d → K))) = some ys ∧
        test ys = true ∧ hilbertListTest473 test i = true ∧ ys ≠ [] ∧
        ∃ x ∈ ys, runFieldChart α table d a E U [x] = true ∧
          (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
            Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
              (Empty.elim : Empty → L)) ∧
          ∃! g : X ⟶ Y, (∀ t, Ucover.f t ≫ g = H.maps Ucover p families t) ∧ g ≫ q = p ∧ IsIso g := by
  obtain ⟨i,le,early,ys,dec,pass,x,mem,run,sem,_⟩ :=
    chartOrbitHit_first473 α field rep table a E U xs valid orbit code hit Ucover p q (H.maps Ucover p families)
  have ok := (fieldDecision_correct (Ω := ℂ) decideAtlas α field rep decideAtlas_correct
    (Query.orbitSentence 1 valid orbit (code x))).mpr sem
  obtain ⟨g,hg,hp,_,_,_,iso⟩ := hilbert_joint_direct_open473 Ucover p q refs H u families
    α field rep valid orbit (code x) ok ambient (charts x run sem)
  refine ⟨i,le,early,ys,dec,pass,?_,?_,x,mem,run,?_,g,⟨hg,hp,iso⟩,?_⟩
  · unfold hilbertListTest473
    rw [dec]
    exact pass
  · intro hempty
    rw [hempty] at mem
    contradiction
  · intro L _ _ _
    exact (fieldDecision_correct (Ω := L) decideAtlas α field rep decideAtlas_correct
      (Query.orbitSentence 1 valid orbit (code x))).mp ok
  · intro h hh
    apply Ucover.hom_ext
    intro t
    exact (hh.1 t).trans (hg t).symm
end Q473Plus.Effect.Payload


