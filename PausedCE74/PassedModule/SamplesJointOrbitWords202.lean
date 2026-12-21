import SamplesGeometricClass196
import SamplesOrbitCriterion201

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

theorem HilbertGlobalData.jointOrbitWords202 {K : Type} [Field K] [NumberField K]
    [Encodable K] [DecidableEq K] (L : Type) [Field L] [IsAlgClosed L] [Algebra K L] (F : GeometricFamily K)
    (U : F.X.OpenCover.{0}) [IsIntegral F.X] [IsSeparated (F.π ≫ F.t)]
    [QuasiCompact (F.π ≫ F.t)] [LocallyOfFiniteType (F.π ≫ F.t)]
    {Y E : Scheme.{0}} [IsIntegral Y] {q : Y ⟶ Spec (.of K)}
    [IsSeparated q] [Smooth q] (refs : SchemeCitations)
    (H : FineHilbertRepresentation q) (u : E ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ F.π ≫ F.t))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (charts : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertGlobalData (L := L) H u U (F.π ≫ F.t) families r valid orbit D))
    :
    ∃ g : F.X ⟶ Y, IsIso g ∧ g ≫ q = F.π ≫ F.t ∧
    ∃ (w : HilbertGlobalData (L := L) H u U (F.π ≫ F.t) families r valid orbit D)
      (lift : AllFibrePoints189 F → hilbertChartPoints U (F.π ≫ F.t) L)
      (code : AllFibrePoints189 F → {z : Fin n → L // Query.holds (id : K → K) valid z}),
      (∀ x, Joint.relation D.2.2.2 (id : K → K) (code x).val (w.param.localCode (lift x))) ∧
      (∀ x, ∀ z : {z : Fin n → L // Query.holds (id : K → K) valid z},
        Joint.relation D.2.2.2 (id : K → K) z.val (w.param.localCode (lift x)) ↔
          (H.classify _ (w.decode z)).val =
            Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ x.2.val ≫ g) ∧
      (∀ j : ℕ, ∀ xs ys : Fin j → AllFibrePoints189 F,
        ∀ zs ts : Fin j → {z : Fin n → L // Query.holds (id : K → K) valid z},
        (∀ i, Joint.relation D.2.2.2 (id : K → K) (zs i).val (w.param.localCode (lift (xs i)))) →
        (∀ i, Joint.relation D.2.2.2 (id : K → K) (ts i).val (w.param.localCode (lift (ys i)))) →
        ((∀ i, Query.holds (id : K → K) orbit (Sum.elim (zs i).val (ts i).val)) ↔ xs = ys)) ∧
      ∀ j : ℕ, ∀ xs : Fin j → AllFibrePoints189 F,
        ∀ zs : Fin j → {z : Fin n → L // Query.holds (id : K → K) valid z},
        (∀ i, Joint.relation D.2.2.2 (id : K → K) (zs i).val (w.param.localCode (lift (xs i)))) →
        ∀ i k, Query.holds (id : K → K) orbit (Sum.elim (zs i).val (zs k).val) ↔ xs i = xs k := by
  obtain ⟨g,iso,base,w,lift,code,rel,recover,_,repeatTest⟩ :=
    HilbertGlobalData.geometricClassifier196 L F U refs H u families α field rep
      r valid orbit D ok charts
  have correct := fieldDecision_correct (Ω := L) decideAtlas α field rep decideAtlas_correct
  have check := (Query.orbitSentence_spec (id : K → K) 1 valid orbit D
    (Empty.elim : Empty → L)).mp ((correct _).mp ok)
  have test := HilbertGlobalData.orbitCriterion201 H u U (F.π ≫ F.t) families r valid orbit D w
  have eq (x : AllFibrePoints189 F)
      (z : {z : Fin n → L // Query.holds (id : K → K) valid z}) :
      Joint.relation D.2.2.2 (id : K → K) z.val (w.param.localCode (lift x)) ↔
      H.classify _ (w.decode (code x)) = H.classify _ (w.decode z) := by
    rw [← test]
    exact ⟨fun hz => check.fiber _ _ _ (rel x) hz,
      fun hz => check.transport _ _ _ (rel x) hz⟩
  refine ⟨g,iso,base,w,lift,code,rel,?_,?_,?_⟩
  · intro x z
    rw [eq,← recover x]
    exact ⟨fun h => congrArg Subtype.val h.symm,fun h => Subtype.ext h.symm⟩
  · intro j xs ys zs ts hz ht
    constructor
    · intro h
      funext i
      let pair : Fin 2 → AllFibrePoints189 F := fun k => if k = 0 then xs i else ys i
      have inj : H.classify _ (w.decode (code (xs i))) =
          H.classify _ (w.decode (code (ys i))) ↔ xs i = ys i := by
        simpa [pair] using (repeatTest 2 pair 0 1).2
      exact inj.mp (((eq _ _).mp (hz i)).trans
        (((test _ _).mp (h i)).trans ((eq _ _).mp (ht i)).symm))
    · rintro rfl i
      exact (test _ _).mpr (((eq _ _).mp (hz i)).symm.trans ((eq _ _).mp (ht i)))
  · intro j xs zs hz i k
    rw [test,← (eq _ _).mp (hz i),← (eq _ _).mp (hz k)]
    exact (repeatTest j xs i k).2

#print axioms HilbertGlobalData.jointOrbitWords202
end Q473Plus.Effect.Payload
