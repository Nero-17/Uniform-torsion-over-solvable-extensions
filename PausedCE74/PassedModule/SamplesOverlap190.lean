import SamplesFibreClass187
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 5500000

theorem HilbertGlobalData.overlapSelection190 {K : Type} [Field K] (F : GeometricFamily K)
    (U : F.X.OpenCover.{0}) {b : Spec (.of K) ⟶ F.B} (hb : F.valid b)
    {Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ F.π ≫ F.t))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertGlobalData (L := K) H u U (F.π ≫ F.t) families r valid orbit D)
    (g : F.X ⟶ Y) [Mono g] (restrict : ∀ i, U.f i ≫ g = H.maps U (F.π ≫ F.t) families i) :
    ∃ (lift : F.points b ↪ hilbertChartPoints U (F.π ≫ F.t) K)
      (code : hilbertChartPoints U (F.π ≫ F.t) K → {z : Fin n → K // Query.holds (id : K → K) valid z}),
      (∀ x, (chartImage U (F.π ≫ F.t) (lift x)).val = x.val) ∧
      (∀ a c, H.classify _ (w.decode (code a)) = H.classify _ (w.decode (code c)) ↔
        chartImage U (F.π ≫ F.t) a = chartImage U (F.π ≫ F.t) c) ∧
      ∀ x : F.points b, ∀ c : hilbertChartPoints U (F.π ≫ F.t) K,
        (chartImage U (F.π ≫ F.t) c).val = x.val →
        ∃! a, a ∈ Set.range lift ∧
          H.classify _ (w.decode (code a)) = H.classify _ (w.decode (code c)) := by
  obtain ⟨lift,hl,_⟩ := fibreChartSection186 F U hb
  obtain ⟨code,_,_,sound,_⟩ := HilbertGlobalData.orderedClassifier185 H u U
    (F.π ≫ F.t) families r valid orbit D w
  have recover (a : hilbertChartPoints U (F.π ≫ F.t) K) :
      (H.classify _ (w.decode (code a))).val = (chartImage U (F.π ≫ F.t) a).val ≫ g := by
    rw [sound,← restrict,← Category.assoc] <;> rfl
  have same (a c : hilbertChartPoints U (F.π ≫ F.t) K) :
      H.classify _ (w.decode (code a)) = H.classify _ (w.decode (code c)) ↔
        chartImage U (F.π ≫ F.t) a = chartImage U (F.π ≫ F.t) c := by
    constructor
    · intro eq
      apply Subtype.ext
      apply (cancel_mono g).mp
      rw [← recover,← recover,eq]
    · intro eq
      apply Subtype.ext
      rw [recover,recover,eq]
  refine ⟨lift,code,hl,same,?_⟩
  intro x c hc
  refine ⟨lift x,⟨⟨x,rfl⟩,(same _ _).mpr (Subtype.ext ((hl x).trans hc.symm))⟩,?_⟩
  rintro d ⟨⟨y,rfl⟩,hd⟩
  have hy : y = x := Subtype.ext ((hl y).symm.trans
    ((congrArg Subtype.val ((same _ _).mp hd)).trans hc))
  exact congrArg lift hy

#print axioms HilbertGlobalData.overlapSelection190
end Q473Plus.Effect.Payload
