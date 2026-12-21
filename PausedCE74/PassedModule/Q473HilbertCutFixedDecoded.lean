import Q473HilbertCutOrderedDecoded
import Q473HilbertCutOrderedHit
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Extend19

open UniformBombieriLang.BirationalTypes
open GeometricFamily GeometricFamily.Ranked Degree GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000
theorem hilbertCutFixedDecoded473 {K J : Type} [Field K] [NumberField K]
    [DecidableEq K] [Encodable K] [Algebra K ℂ] {n d : ℕ} [Fintype J] [DecidableEq J]
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (table : ℕ → List ℚ)
    (E U : List (EquationCode J))
    (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (Ucover : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (Ucover.f i ≫ p))
    (ambient : ℕ)
    (P : Set (MvPolynomial J K))
    (equations : ∀ s ∈ E, decodeEquation (chartAtoms α table) s ∈ P)
    (b : Spec (.of K) ⟶ (cutFamily P d).B) (hb : (cutFamily P d).valid b) :
    ∃ (a : Fin d → K) (rows : (cutFamily P d).points b ↪ coefficientFibre P d a),
    ∀ {m : ℕ} (points : Fin m ↪ (cutFamily P d).points b)
      (pool : Finset (Fin m)) {l : ℕ} (idx : Fin l → ↥pool),
      ∃ xs : List (J × Fin d → K), xs.length = l ∧
        xs = List.ofFn (fun i => (rows (points (idx i).val)).val) ∧
        (∀ i j, (rows (points (idx i).val)).val = (rows (points (idx j).val)).val ↔ idx i = idx j) ∧
        (∀ x ∈ xs, ∀ s ∈ E, ∀ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
          ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) = 0) ∧
        ∀ x ∈ xs, ∀
    (opened : ∀ s ∈ U, ∃ i : Fin d, MvPolynomial.aeval (Sum.elim a x)
      ((universalResidue d (decodeEquation (chartAtoms α table) s)).coeff i.val) ≠ 0)
    (w : HilbertEmbeddedCones (L := ℂ) H u Ucover p families ambient valid orbit D)
    (graph : ∀ (z : Fin n → ℂ) (t : Fin D.1 → ℂ),
      Joint.relation D.2.2.2 (id : K → K) z t ↔ w.actualGraph473 z t)
    (covers : ∀ z : Fin n → ℂ, Query.holds (id : K → K) valid z → ∃ t, w.actualGraph473 z t)
    (target : ∀ z t, w.actualGraph473 z t → D.2.2.1.holds (id : K → K) t)
    (unique : ∀ z t s, w.actualGraph473 z t → w.actualGraph473 z s → t = s)
    (same : ∀ z v t, w.actualGraph473 z t → w.actualGraph473 v t →
      Query.holds (id : K → K) orbit (Sum.elim z v))
    (charts : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Nonempty (HilbertEmbeddedCones (L := L) H u Ucover p families ambient valid orbit D)),
    letI : Encodable (J × Fin d → K) := finiteCoefficients473 (J × Fin d) K
    let test := fun ys => chartOrbitHit α table a E U ys valid orbit (fun _ => D)
      (fieldDecision decideAtlas α field rep)
    ∃ i ≤ Encodable.encode xs, i ≠ Encodable.encode ([] : List (J × Fin d → K)) ∧  (∀ j < i, hilbertListTest473 test j = false) ∧
      ∃ ys : List (J × Fin d → K), (Encodable.decode i : Option (List (J × Fin d → K))) = some ys ∧
        test ys = true ∧ hilbertListTest473 test i = true ∧ ys ≠ [] ∧
        ∃ x ∈ ys, runFieldChart α table d a E U [x] = true ∧
          (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
            Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit D)
              (Empty.elim : Empty → L)) ∧
          ∃! g : X ⟶ Y, (∀ t, Ucover.f t ≫ g = H.maps Ucover p families t) ∧ g ≫ q = p ∧ IsIso g := by
  obtain ⟨a,rows,ordered⟩ := hilbertCutOrderedDecoded473 α field rep table E U valid orbit
    (fun _ => D) Ucover p q refs H u families ambient P equations b hb
  refine ⟨a,rows,?_⟩
  intro m points pool l idx
  obtain ⟨xs,len,order,repeatEq,closed,run⟩ := ordered points pool idx
  refine ⟨xs,len,order,repeatEq,closed,?_⟩
  intro x hx opened w graph covers target unique same charts
  exact run x hx opened w graph covers target unique same (fun _ _ _ => charts)
end Q473Plus.Effect.Payload
