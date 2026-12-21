import Q473HilbertFirstOverlapFamilies
import Q473HilbertFirstClassificationPullback
import Q473HilbertPullClass
import Q473HilbertJointDirectOpen
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_first_triple_families473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (codes : ℕ → PresentationCode K n) (D : PresentationCode K n)
    (j : ℕ) (hj : codes j = D)
    (semantic : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit D)
      (Empty.elim : Empty → ℂ))
    (ambient : ℕ)
    (charts : ∀ i ≤ j, Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit (codes i) = true →
      (∀ t < i, Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit (codes t) ≠ true) →
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit (codes i))) :
    ∃ i ≤ j, scanOrbit1113 (fieldDecision decideAtlas α field rep) 1 valid orbit codes (j+1) = Option.some i ∧
      (∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
        Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit (codes i))
          (Empty.elim : Empty → L)) ∧
      ∀ (T : Scheme.{0}) (t : T ⟶ Spec (.of K)) (i k l : U.I₀)
        (a : T ⟶ U.X i) (b : T ⟶ U.X k) (c : T ⟶ U.X l)
        (ha : a ≫ U.f i ≫ p = t) (hb : b ≫ U.f k ≫ p = t) (hc : c ≫ U.f l ≫ p = t),
        a ≫ U.f i = b ≫ U.f k → b ≫ U.f k = c ≫ U.f l →
        H.pullClass473 (families i) a ha = H.pullClass473 (families k) b hb ∧
        H.pullClass473 (families k) b hb = H.pullClass473 (families l) c hc ∧
        H.pullClass473 (families i) a ha = H.pullClass473 (families l) c hc := by
  obtain ⟨idx, le, hit, sem, g, h, hg, hp, left, right, lifts, compare⟩ :=
    hilbert_first_classification_pullback473 U p q refs H u families α field rep valid orbit
      codes D j hj semantic ambient charts
  refine ⟨idx, le, hit, sem, ?_⟩
  intro T t
  have pair : ∀ (i k : U.I₀) (a : T ⟶ U.X i) (b : T ⟶ U.X k)
      (ha : a ≫ U.f i ≫ p = t) (hb : b ≫ U.f k ≫ p = t), a ≫ U.f i = b ≫ U.f k →
      H.pullClass473 (families i) a ha = H.pullClass473 (families k) b hb := by
    intro i k a b ha hb ab
    apply (H.classify t).injective
    apply Subtype.ext
    rw [H.pullClass473_val, H.pullClass473_val]
    exact (compare T i k a b).mp ab
  intro i k l a b c ha hb hc ab bc
  have first := pair i k a b ha hb ab
  have second := pair k l b c hb hc bc
  exact ⟨first, second, first.trans second⟩
#print axioms hilbert_first_triple_families473
theorem theta_even_tensor_independent473 {G : Type} [CommGroup G]
    (A B : G) (N : ℕ) (torsion : (A / B) ^ 2 = 1) : A ^ (2*N) = B ^ (2*N) := by
  have h : (A / B) ^ (2*N) = 1 := by rw [pow_mul, torsion, one_pow]
  rw [div_pow] at h
  exact div_eq_one.mp h
#print axioms theta_even_tensor_independent473
end Q473Plus.Effect.Payload
