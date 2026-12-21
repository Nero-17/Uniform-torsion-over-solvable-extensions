import Q473HilbertLocalScaleCover
import Q473HilbertUnitOrbitEntries
import Q473HilbertRetractionUnitUniversal
import Q473HilbertUnitOrbit
import Q473HilbertRetractionScaleUniversal
import Q473HilbertRetractionLower
import Q473HilbertTrdegScaleUniversal
open AlgebraicGeometry.Scheme.IdealSheafData
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
attribute [local instance] specializationOrder

open Q473Plus.Effect.FiniteProof.Strat23Support

open Q473Plus.HilbertConeGraph
inductive HilbertLocalEntryWitness473 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) : Prop where
  | mk
    (P : Scheme.{0})
    (emb : X ⟶ P)
    (mono : Mono (prod.lift p emb))
    [immersed : IsPreimmersion (prod.lift p emb)]
    (chart : ∀ j : Fin D.1, Spec (.of (MvPolynomial {i : Fin D.1 // i ≠ j} K)) ⟶ P)
    [chartsMono : ∀ j, Mono (chart j)]
    (v : markedPoints p L → Fin D.1 → L)
    (nz : ∀ x, ∃ i, v x i ≠ 0)
    (geom : ∀ x (j : Fin D.1), v x j ≠ 0 →
    HilbertParameterCode.pivotPoint K j (v x) ≫ chart j = x.val ≫ emb)
    (support : ∀ (x : markedPoints p L) j (z : Fin D.1 → L),
    HilbertParameterCode.pivotPoint K j z ≫ chart j = x.val ≫ emb → v x j ≠ 0)
    (unit : ∀ x : Fin D.1 → L, D.2.2.1.holds (id : K → K) x → HilbertParameterCode.FirstUnit x)
    (cover : ∀ x : Fin D.1 → L, D.2.2.1.holds (id : K → K) x →
      ∃ (i : U.I₀) (z : markedPoints (U.f i ≫ p) L) (a : L), a ≠ 0 ∧
        x = a • v (hilbertLocalMarkedImage473 U p i z))
    (M : Type)
    (A : markedPoints q L → Type)
    [groups : ∀ y, AddCommGroup (A y)]
    (coords : ∀ y, A y → Fin r → L)
    (marks : ∀ y, M → A y)
    (nonzero : ∀ y x, coords y x ≠ 0)
    (Q : Scheme.{0}) (incl : E ⟶ Q) [inclMono : Mono (prod.lift u incl)]
    (points : ∀ y, A y ↪ (Spec (.of L) ⟶ E))
    (overPoint : ∀ y x, points y x ≫ u = y.val)
    (affine : ∀ i : Fin r, Spec (.of (MvPolynomial {j : Fin r // j ≠ i} K)) ⟶ Q)
    (represents : ∀ y x i, coords y x i ≠ 0 →
      HilbertParameterCode.pivotPoint K i (coords y x) ≫ affine i = points y x ≫ incl)
    (reflect : ∀ y z (e : (Fin r → L) ≃ₗ[L] (Fin r → L)) (f : A y ≃+ A z),
    (∀ x, ∃ a : L, a ≠ 0 ∧ e (coords y x) = a • coords z (f x)) →
    (∀ j, f (marks y j) = marks z j) → y = z)
    (admissible : (∀ i : Label M, Set (slots i → Fin r → L)) → Prop)
    (code : {s // admissible s} ↪ (Fin n → L))
    (framed : ∀ (y : markedPoints q L) (a : (Fin r → L) ≃ₗ[L] (Fin r → L)),
    admissible (hilbertPush (fun v => a v) (family L (coords y) (marks y))))
    (graph : ∀ a : hilbertChartPoints U p L, ∃ b,
      Joint.relation D.2.2.2 (id : K → K)
        (HilbertConeEncode.f (family L (coords (H.classify _ (H.fibre (families a.1) a.2))) (marks (H.classify _ (H.fibre (families a.1) a.2))))
          code (framed _) b)
        ((HilbertParameterCode.ofMovingPivot U emb mono chart v nz geom).localCode a))
    (test : ∀ x z : Fin n → L, Query.holds (id : K → K) orbit (Sum.elim x z) ↔
    ∃ A B : Matrix (Fin r) (Fin r) L,
      (∀ i j, (∑ k, A i k * B k j) = if i = j then 1 else 0) ∧
      (∀ i j, (∑ k, B i k * A k j) = if i = j then 1 else 0) ∧
      hilbertConeTransport (hilbertFrameCode code) A x z)
    (legal : ∀ s, Query.holds (id : K → K) valid (code s)) :
    HilbertLocalEntryWitness473 H u U p families r valid orbit D (L := L)

theorem hilbert_local_entry_universal473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    [∀ W : irreducibleComponents X, QuasiSober W.val]
    [∀ y : Y, QuasiSober (closure ({y} : Set Y))]
    {d : ℕ} (V : Y.OpenCover.{0})
    (B T : V.I₀ → Type) [∀ i, Finite (B i)] [∀ i, Finite (T i)]
    (E : ∀ i, List (MvPolynomial (B i ⊕ T i) K))
    (g : ∀ i, MvPolynomial (B i ⊕ T i) K)
    (small : ∀ i, Nat.card (B i ⊕ T i) ≤ d)
    (e : ∀ i, V.X i ≅ (chartFamily (E i) (g i)).X)
    (sections : ∀ S : Closeds X, (S : Set X) ∈ irreducibleComponents X →
      ∀ [IsIntegral (vanishingIdeal S).subscheme],
        letI := baseField ((vanishingIdeal S).subschemeι ≫ p)
        ∃ (z : Fin d → (vanishingIdeal S).subscheme.functionField)
          (A : Subalgebra K (vanishingIdeal S).subscheme.functionField)
          (hz : ∀ i, z i ∈ A) (r : A →ₐ[K] MvPolynomial (Fin d) K),
          ∀ i, r ⟨z i, hz i⟩ = MvPolynomial.X i)
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      HilbertLocalEntryWitness473 (L := L) H u U p families ambient valid orbit D)
    :
    ∃ A : H.Family p, (∀ i, H.familyAlong473 A (U.f i) = families i) ∧
    ∃ g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧ IsIso g ∧
      (H.classify p A).val = g ∧
      (∀ (T : Scheme.{0}) (t : T ⟶ Spec (.of K)) (B : H.Family t),
        ∃! h : T ⟶ X, h ≫ p = t ∧
          (H.classify _ (H.familyAlong473 A h)).val = (H.classify t B).val) ∧
      ∀ (L : Type) [Field L] [Algebra K L],
        Function.Bijective (fun z : markedPoints p L => H.fibre A z) := by
  refine hilbert_retraction_unit_universal473 U p q refs H u families (d := d)
    V B T E g small e sections α field rep valid orbit D ok ambient ?_
  intro L _ _ _
  cases embedded L with
  | @mk P emb mono immersed chart chartsMono v nz geom support unit cover M A groups coords marks nonzero Q incl inclMono points overPoint affine represents reflect admissible code framed graph test legal =>
    letI : IsPreimmersion (prod.lift p emb) := immersed
    letI : ∀ j, Mono (chart j) := chartsMono
    letI : ∀ y, AddCommGroup (A y) := groups
    letI : Mono (prod.lift u incl) := inclMono
    refine HilbertUnitWitness473.mk P emb mono chart v nz geom support unit ?_
      M A coords marks nonzero Q incl points overPoint affine represents reflect admissible
      code framed graph ?_ legal
    · intro x hx
      exact hilbertLocalScaleCover473 U p v x (cover x hx)
    · intro x z
      exact (test x z).trans (hilbertUnitOrbitEntries473
        (fun a => hilbertConeTransport (hilbertFrameCode code) a x z)).symm

#print axioms hilbert_local_entry_universal473
end Q473Plus.Effect.Payload
