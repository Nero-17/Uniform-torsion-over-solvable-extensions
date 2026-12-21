import Q473HilbertRowsPush
import HilbertEmbeddedCones

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query HilbertSingle
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} {H : FineHilbertRepresentation q}
    {u : E ⟶ Y} {U : X.OpenCover.{0}} {p : X ⟶ Spec (.of K)}
    {families : ∀ i, H.Family (U.f i ≫ p)}
    {n r : ℕ} {valid : Query K (Fin n)} {orbit : Query K (Fin n ⊕ Fin n)}
    {D : PresentationCode K n}
    (w : HilbertEmbeddedCones (L := L) H u U p families r valid orbit D)

theorem hilbert_rows_code_test473 (s t : {S // w.admissible S}) :
    Query.holds (id : K → K) valid (w.code s) ∧
    Query.holds (id : K → K) valid (w.code t) ∧
    (Query.holds (id : K → K) orbit (Sum.elim (w.code s) (w.code t)) ↔
      ∃ A B : Matrix (Fin r) (Fin r) L, A * B = 1 ∧ B * A = 1 ∧
        ∀ i y, y ∈ t.val i ↔ B.mulVec ∘ y ∈ s.val i) := by
  refine ⟨w.legal s, w.legal t, ?_⟩
  rw [w.test]
  constructor
  · rintro ⟨A,B,ab,ba,S,⟨hs,es⟩,⟨ht,et⟩⟩
    have e : S = s.val := congrArg Subtype.val (w.code.injective es)
    subst S
    have h : hilbertPush A.mulVec s.val = t.val :=
      congrArg Subtype.val (w.code.injective et)
    refine ⟨A,B,ab,ba,?_⟩
    intro i y
    rw [← h]
    exact chartRows_push_inverse473 s.val A B ab ba i y
  · rintro ⟨A,B,ab,ba,h⟩
    have e : hilbertPush A.mulVec s.val = t.val := by
      funext i
      ext y
      exact (chartRows_push_inverse473 s.val A B ab ba i y).trans (h i y).symm
    refine ⟨A,B,ab,ba,s.val,⟨s.property,rfl⟩,?_⟩
    change hilbertFrameCode w.code (w.code t) (hilbertPush A.mulVec s.val)
    rw [e]
    exact ⟨t.property,rfl⟩

theorem hilbert_rows_code_slot473 [DecidableEq L] {G : Type} [Fintype G] {d : ℕ}
    (s t : {S // w.admissible S}) (i : w.I) (slot : w.arity i)
    (pivot : G ↪ Exp r d) (z : Free pivot → K)
    (rest : (w.arity i → Fin r → L) → Prop)
    (rows : ∀ x, x ∈ s.val i ↔ rest x ∧ x slot ∈ chartRowsLocus473 pivot z)
    (hit : Query.holds (id : K → K) orbit (Sum.elim (w.code s) (w.code t))) :
    ∃ A B : Matrix (Fin r) (Fin r) L, A * B = 1 ∧ B * A = 1 ∧
      (∀ j y, y ∈ t.val j ↔ B.mulVec ∘ y ∈ s.val j) ∧
      ∀ y, y ∈ t.val i ↔ rest (B.mulVec ∘ y) ∧
        (Finset.univ : Finset G).filter (fun j =>
          (∑ e, algebraMap K L (chartRow pivot (pad pivot z) j e) *
            monomial (B.mulVec (y slot)) e) ≠ 0) = ∅ := by
  obtain ⟨A,B,ab,ba,h⟩ := (hilbert_rows_code_test473 w s t).2.2.mp hit
  refine ⟨A,B,ab,ba,h,?_⟩
  intro y
  exact (h i y).trans ((chartRows_push_inverse473 s.val A B ab ba i y).symm.trans
    (chartRows_push_test473 s.val A B ab ba i slot pivot z rest rows y))

end Q473Plus.Effect.Payload
