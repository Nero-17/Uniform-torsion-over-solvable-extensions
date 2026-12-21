import Q473HilbertListFirst
import Q473HilbertActualClassifies
import Q473HilbertMatrixSample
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

theorem hilbertMatrixFirst473 [NumberField K] [DecidableEq K] [Algebra K ℂ] [Encodable K]
    {J : Type} {d : ℕ} [Encodable (J × Fin d → K)] (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ) (a : Fin d → K)
    (E O : List (EquationCode J)) (code : (J × Fin d → K) → PresentationCode K n)
    (x : J × Fin d → K)
    (closed : ∀ s ∈ E, ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0)
    (opened : ∀ s ∈ O, ∃ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) ≠ 0)
    (w : HilbertEmbeddedCones (L := ℂ) H u U p families r valid orbit (code x))
    (matrix : ∀ (z : Fin n → ℂ) (t : Fin (code x).1 → ℂ),
      Joint.relation (code x).2.2.2 (id : K → K) z t ↔
      ∃ b : hilbertChartPoints U p ℂ,
        (HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode b = t ∧
        ∃ A B : Matrix (Fin r) (Fin r) ℂ, A * B = 1 ∧ B * A = 1 ∧
          hilbertConeTransport (hilbertFrameCode w.code) A
            (HilbertConeEncode.f (w.cones (H.classify _ (H.fibre (families b.1) b.2)))
              w.code (w.framed _) (LinearEquiv.refl ℂ _)) z)
    (cover : ∀ z : Fin n → ℂ, Query.holds (id : K → K) valid z → ∃ t, w.actualGraph473 z t)
    (target : ∀ z t, w.actualGraph473 z t → (code x).2.2.1.holds (id : K → K) t)
    (unique : ∀ z t s, w.actualGraph473 z t → w.actualGraph473 z s → t = s)
    (same : ∀ z v t, w.actualGraph473 z t → w.actualGraph473 v t →
      Query.holds (id : K → K) orbit (Sum.elim z v)) :
    let test := fun ys => chartOrbitHit α table a E O ys valid orbit code
      (fieldDecision decideAtlas α field rep)
    ∃ i ≤ Encodable.encode [x], (∃ ys : List (J × Fin d → K),
      (Encodable.decode i : Option (List (J × Fin d → K))) = some ys ∧ test ys = true) ∧
      ∀ j < i, hilbertListTest473 test j = false := by
  have h := w.actualClassifies473
    (fun z t => (matrix z t).trans (w.matrixOrbitGraph473 z t).symm) cover target unique same
  have hit := chartOrbitSample473 α field rep table a E O [x] valid orbit code x
    (List.mem_singleton.mpr rfl) closed opened h [x] (Or.inl rfl)
  exact (hilbertListFirst473 (fun ys => chartOrbitHit α table a E O ys valid orbit code
    (fieldDecision decideAtlas α field rep)) [x] hit).2

#print axioms hilbertMatrixFirst473
end Q473Plus.Effect.Payload
