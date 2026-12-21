import SamplesFibreChart186

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 5500000

theorem HilbertGlobalData.fibreClassifier187 {K : Type} [Field K] (F : GeometricFamily K)
    (U : F.X.OpenCover.{0}) {b : Spec (.of K) ⟶ F.B} (hb : F.valid b)
    {Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ F.π ≫ F.t))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertGlobalData (L := K) H u U (F.π ≫ F.t) families r valid orbit D)
    (g : F.X ⟶ Y) (restrict : ∀ i, U.f i ≫ g = H.maps U (F.π ≫ F.t) families i) :
    ∃ (lift : F.points b ↪ hilbertChartPoints U (F.π ≫ F.t) K)
      (code : F.points b → {z : Fin n → K // Query.holds (id : K → K) valid z}),
      (∀ x, (chartImage U (F.π ≫ F.t) (lift x)).val = x.val) ∧
      (∀ x, Joint.relation D.2.2.2 (id : K → K) (code x).val (w.param.localCode (lift x))) ∧
      (∀ x, (H.classify _ (w.decode (code x))).val = x.val ≫ g) ∧
      ∀ j : ℕ, ∀ xs : Fin j → F.points b, ∀ i k,
        (lift (xs i) = lift (xs k) ↔ xs i = xs k) ∧
        (H.classify _ (w.decode (code (xs i))) = H.classify _ (w.decode (code (xs k))) ↔
          (xs i).val ≫ g = (xs k).val ≫ g) ∧
        (Mono g → (code (xs i) = code (xs k) ↔ xs i = xs k)) := by
  obtain ⟨lift,hl,_⟩ := fibreChartSection186 F U hb
  obtain ⟨code,_,relation,sound,_⟩ := HilbertGlobalData.orderedClassifier185 H u U
    (F.π ≫ F.t) families r valid orbit D w
  have recover (x : F.points b) :
      (H.classify _ (w.decode (code (lift x)))).val = x.val ≫ g := by
    rw [sound,← restrict,← Category.assoc]
    exact congrArg (fun z => z ≫ g) (hl x)
  refine ⟨lift,fun x => code (lift x),hl,fun x => relation (lift x),recover,?_⟩
  intro j xs i k
  refine ⟨lift.injective.eq_iff,?_,?_⟩
  · rw [← recover,← recover]
    exact ⟨congrArg Subtype.val,Subtype.ext⟩
  · intro mono
    constructor
    · intro he
      apply Subtype.ext
      apply (cancel_mono g).mp
      change code (lift (xs i)) = code (lift (xs k)) at he
      rw [← recover,← recover,he]
    · intro he
      rw [he]

#print axioms HilbertGlobalData.fibreClassifier187
end Q473Plus.Effect.Payload

