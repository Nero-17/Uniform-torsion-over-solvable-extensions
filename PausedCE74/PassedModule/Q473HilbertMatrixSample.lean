import Q473HilbertPrecheckGraph
import Q473HilbertCheckedActualGraph
import Q473HilbertChartSample

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags Q473Plus.Effect.FiniteProof.Extend19
set_option maxHeartbeats 7500000

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y Z : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    {H : FineHilbertRepresentation q} {u : Z ⟶ Y} {U : X.OpenCover.{0}}
    {p : X ⟶ Spec (.of K)} {families : ∀ i, H.Family (U.f i ≫ p)}
    {n r : ℕ} {valid : Query K (Fin n)} {orbit : Query K (Fin n ⊕ Fin n)}
    {D : PresentationCode K n}

theorem HilbertEmbeddedCones.matrixOrbitGraph473
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)
    (x : Fin n → L) (t : Fin D.1 → L) :
    w.actualGraph473 x t ↔
      ∃ a : hilbertChartPoints U p L,
        (HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a = t ∧
        ∃ A B : Matrix (Fin r) (Fin r) L, A * B = 1 ∧ B * A = 1 ∧
          hilbertConeTransport (hilbertFrameCode w.code) A
            (HilbertConeEncode.f (w.cones (H.classify _ (H.fibre (families a.1) a.2)))
              w.code (w.framed _) (LinearEquiv.refl L _)) x := by
  rw [w.actualGraphOrbit473 (fun _ => LinearEquiv.refl L _) x t]
  apply exists_congr
  intro a
  exact and_congr_right fun _ => w.test _ _

theorem hilbertMatrixSample473 [NumberField K] [DecidableEq K] [Algebra K ℂ] [Encodable K]
    {J : Type} {d : ℕ} (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ) (a : Fin d → K)
    (E O : List (EquationCode J)) (code : (J × Fin d → K) → PresentationCode K n)
    (x : J × Fin d → K)
    (closed : ∀ s ∈ E, ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0)
    (opened : ∀ s ∈ O, ∃ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) ≠ 0)
    (w : HilbertEmbeddedCones (L := ℂ) H u U p families r valid orbit (code x))
    (classifies : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
      (Empty.elim : Empty → ℂ)) :
    chartOrbitHit α table a E O [x] valid orbit code
      (fieldDecision decideAtlas α field rep) = true ∧
    ∀ (z : Fin n → ℂ) (t : Fin (code x).1 → ℂ),
      Joint.relation (code x).2.2.2 (id : K → K) z t ↔
      ∃ b : hilbertChartPoints U p ℂ,
        (HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode b = t ∧
        ∃ A B : Matrix (Fin r) (Fin r) ℂ, A * B = 1 ∧ B * A = 1 ∧
          hilbertConeTransport (hilbertFrameCode w.code) A
            (HilbertConeEncode.f (w.cones (H.classify _ (H.fibre (families b.1) b.2)))
              w.code (w.framed _) (LinearEquiv.refl ℂ _)) z := by
  have correct := fieldDecision_correct (Ω := ℂ) decideAtlas α field rep decideAtlas_correct
  have ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit (code x) = true :=
    (correct _).mpr classifies
  refine ⟨chartOrbitSample473 α field rep table a E O [x] valid orbit code x
    (List.mem_singleton.mpr rfl) closed opened classifies [x] (Or.inl rfl), ?_⟩
  intro z t
  exact (w.checkedActualGraph473 α field rep ok z t).trans (w.matrixOrbitGraph473 z t)

#print axioms HilbertEmbeddedCones.matrixOrbitGraph473
#print axioms hilbertMatrixSample473
end Q473Plus.Effect.Payload
