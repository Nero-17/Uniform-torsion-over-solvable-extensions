import HilbertEmbeddedCones
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags

theorem hilbert_pivot_meet473 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X P : Scheme.{0}} (p : X ⟶ Spec (.of K)) (emb : X ⟶ P)
    {n : ℕ} (D : PresentationCode K n)
    (chart : ∀ j : Fin D.1, Spec (.of (MvPolynomial {i : Fin D.1 // i ≠ j} K)) ⟶ P)
    (hit : ∀ x : Fin D.1 → L, D.2.2.1.holds (id : K → K) x → ∀ j, x j ≠ 0 →
      ∃ y : markedPoints p L, HilbertParameterCode.pivotPoint K j x ≫ chart j = y.val ≫ emb) :
    ∀ x : Fin D.1 → L, D.2.2.1.holds (id : K → K) x → ∀ j, x j ≠ 0 →
      Nonempty ↥(pullback (prod.lift p emb)
        (prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L)))
          (HilbertParameterCode.pivotPoint K j x ≫ chart j))) := by
  intro x hx j hj
  obtain ⟨y, he⟩ := hit x hx j hj
  have e : y.val ≫ prod.lift p emb = 𝟙 (Spec (.of L)) ≫
      prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K L)))
        (HilbertParameterCode.pivotPoint K j x ≫ chart j) := by
    apply prod.hom_ext
    · simp only [Category.assoc, prod.lift_fst, Category.id_comp, y.property]
    · simp only [Category.assoc, prod.lift_snd, Category.id_comp, he]
  exact ⟨(pullback.lift y.val (𝟙 (Spec (.of L))) e) (IsLocalRing.closedPoint L)⟩

end Q473Plus.Effect.Payload
