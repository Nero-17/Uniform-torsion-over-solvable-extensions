import Q473HilbertActualGraphComparison
import Q473HilbertActualClassifies
import Q473HilbertDecodedRun
import Q473HilbertChartSample
import Q473HilbertFirstNonempty
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

open UniformBombieriLang.BirationalTypes
open GeometricFamily GeometricFamily.Ranked Degree GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000
theorem hilbertSeparatedDecodedWitness473 {K J : Type} [Field K] [NumberField K]
    [DecidableEq K] [Encodable K] [Algebra K ℂ] {n d : ℕ} [Fintype J] [DecidableEq J]
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ) (a : Fin d → K)
    (E U : List (EquationCode J))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (code : (J × Fin d → K) → PresentationCode K n)
    (x : J × Fin d → K)
    (closed : ∀ s ∈ E, ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0)
    (opened : ∀ s ∈ U, ∃ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) ≠ 0)
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (Ucover : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (Ucover.f i ≫ p))
    (ambient : ℕ)
    (w : HilbertEmbeddedCones (L := ℂ) H u Ucover p families ambient valid orbit (code x))
    (graph : ∀ (z : Fin n → ℂ) (t : Fin (code x).1 → ℂ),
      Joint.relation (code x).2.2.2 (id : K → K) z t ↔ w.actualGraph473 z t)
    (covers : ∀ z : Fin n → ℂ, Query.holds (id : K → K) valid z → ∃ t, w.actualGraph473 z t)
    (target : ∀ z t, w.actualGraph473 z t → (code x).2.2.1.holds (id : K → K) t)
    (separate : ∀ a b : hilbertChartPoints Ucover p ℂ,
      chartImage Ucover p a = chartImage Ucover p b ↔
      H.classify _ (H.fibre (families a.1) a.2) = H.classify _ (H.fibre (families b.1) b.2))
    (charts : ∀ x, runFieldChart α table d a E U [x] = true →
      Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
        (Empty.elim : Empty → ℂ) →
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Nonempty (HilbertEmbeddedCones (L := L) H u Ucover p families ambient valid orbit (code x))) :
    letI : Encodable (J × Fin d → K) := finiteCoefficients473 (J × Fin d) K
    let test := fun ys => chartOrbitHit α table a E U ys valid orbit code
      (fieldDecision decideAtlas α field rep)
    ∃ i ≤ Encodable.encode [x], i ≠ Encodable.encode ([] : List (J × Fin d → K)) ∧  (∀ j < i, hilbertListTest473 test j = false) ∧
      ∃ ys : List (J × Fin d → K), (Encodable.decode i : Option (List (J × Fin d → K))) = some ys ∧
        test ys = true ∧ hilbertListTest473 test i = true ∧ ys ≠ [] ∧
        ∃ x ∈ ys, runFieldChart α table d a E U [x] = true ∧
          (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
            Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (code x))
              (Empty.elim : Empty → L)) ∧
          ∃! g : X ⟶ Y, (∀ t, Ucover.f t ≫ g = H.maps Ucover p families t) ∧ g ≫ q = p ∧ IsIso g := by
  letI : Encodable (J × Fin d → K) := finiteCoefficients473 (J × Fin d) K
  have unique : ∀ z t s, w.actualGraph473 z t → w.actualGraph473 z s → t = s := by
    intro z t s ht hs
    exact (w.actualGraphComparison473 separate z z t s ht hs).mp
      (w.actualGraphSource473 z t ht).2
  have same : ∀ z v t, w.actualGraph473 z t → w.actualGraph473 v t →
      Query.holds (id : K → K) orbit (Sum.elim z v) := by
    intro z v t hz hv
    exact (w.actualGraphComparison473 separate z v t t hz hv).mpr rfl
  have classifies := w.actualClassifies473 graph covers target unique same
  have hit := chartOrbitSample473 α field rep table a E U [x] valid orbit code
    x (List.mem_singleton.mpr rfl) closed opened classifies [x] (Or.inl rfl)
  obtain ⟨i, b, early, ys, dec, pass, run, ne, data⟩ :=
    hilbertDecodedRun473 α field rep table a E U [x] valid orbit code hit
      Ucover p q refs H u families ambient charts
  refine ⟨i, b, ?_, early, ys, dec, pass, run, ne, data⟩
  intro h
  rw [h, Encodable.encodek] at dec
  exact ne (Option.some.inj dec.symm)
end Q473Plus.Effect.Payload



