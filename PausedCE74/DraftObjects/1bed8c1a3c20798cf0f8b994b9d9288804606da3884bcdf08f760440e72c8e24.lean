import Q473HilbertChartOrbitData
import Q473HilbertHitCones
import HilbertEmbeddedCones

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

set_option maxHeartbeats 5000000 in
theorem chartHitConesOrbitAndIso {K J : Type} [Field K] [NumberField K]
    [Algebra K ℂ] [Encodable K] [DecidableEq K] {n d : ℕ}
    {X Y Z : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p)) (ambient : ℕ)
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ) (a : Fin d → K)
    (E N : List (EquationCode J)) (xs : List (J × Fin d → K))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin d → K) → PresentationCode K n)
    (hit : chartOrbitHit α table a E N xs valid orbit code
      (fieldDecision decideAtlas α field rep) = true) :
    ∃ x ∈ xs, runFieldChart α table d a E N [x] = true ∧
      Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit (code x) = true ∧
      ((∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit (code x))) →
        Nonempty (HilbertOrbitData U p q (H.maps U p families) ℂ) ∧
        ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧ IsIso g) := by
  obtain ⟨x,hx,localHit,ok,glue⟩ := chartHitConesIso U p q refs H u families ambient
    α field rep table a E N xs valid orbit code hit
  refine ⟨x,hx,localHit,ok,?_⟩
  intro chartsData
  refine ⟨?_, glue chartsData⟩
  have single : chartOrbitHit α table a E N [x] valid orbit code
      (fieldDecision decideAtlas α field rep) = true := by
    unfold chartOrbitHit
    refine List.any_eq_true.mpr ⟨x, by simp, ?_⟩
    simp only [localHit, ok, Bool.true_and]
  obtain ⟨y,hy,_,_,classify⟩ := chartOrbitHit_data α field rep table a E N [x]
    valid orbit code single U p q (H.maps U p families)
  obtain rfl := List.mem_singleton.mp hy
  obtain ⟨cones⟩ := chartsData ℂ
  obtain ⟨interp⟩ := HilbertEmbeddedCones.interpret H u U p families ambient
    valid orbit _ α field rep ok cones
  exact classify interp

#print axioms chartHitConesOrbitAndIso
end Q473Plus.Effect.Payload

