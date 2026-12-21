import SamplesJointOrbitWords202
import SamplesConeData203

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

theorem HilbertGlobalData.coneOrbitWords204 {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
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
    (cones : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertChartCones (L := L) H u U (F.π ≫ F.t) families r valid orbit D))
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
  apply HilbertGlobalData.jointOrbitWords202 L F U refs H u families α field rep r valid orbit D ok
  intro M _ _ _
  obtain ⟨w⟩ := cones M
  exact HilbertChartCones.globalSamples203 H u U (F.π ≫ F.t) families r valid orbit D
    α field rep ok w

#print axioms HilbertGlobalData.coneOrbitWords204
end Q473Plus.Effect.Payload
