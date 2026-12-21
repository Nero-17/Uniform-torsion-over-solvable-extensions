import SamplesJointClass189
import Q473HilbertFamilyAlong

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
set_option maxHeartbeats 7500000

theorem HilbertGlobalData.jointDecodedFamily473 {K : Type} [Field K] [NumberField K]
    [Encodable K] [DecidableEq K] (F : GeometricFamily K)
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
    (w : HilbertGlobalData (L := K) H u U (F.π ≫ F.t) families r valid orbit D) :
    ∃ g : F.X ⟶ Y, IsIso g ∧ g ≫ q = F.π ≫ F.t ∧
    ∃ (lift : AllFibrePoints189 F → hilbertChartPoints U (F.π ≫ F.t) K)
      (code : AllFibrePoints189 F → {z : Fin n → K // Query.holds (id : K → K) valid z}),
      (∀ x, (chartImage U (F.π ≫ F.t) (lift x)).val = x.2.val) ∧
      (∀ x, Joint.relation D.2.2.2 (id : K → K) (code x).val (w.param.localCode (lift x))) ∧
      (∀ x, (H.classify _ (w.decode (code x))).val = x.2.val ≫ g) ∧
      ∃ A : H.Family (F.π ≫ F.t), (H.classify _ A).val = g ∧
        (∀ x, w.decode (code x) = H.fibre A (chartImage U (F.π ≫ F.t) (lift x))) ∧
        Function.Injective (fun x => H.fibre A (chartImage U (F.π ≫ F.t) (lift x))) ∧
        ∀ xs : List (AllFibrePoints189 F),
          (xs.map code).map w.decode =
            xs.map (fun x => H.fibre A (chartImage U (F.π ≫ F.t) (lift x))) := by
  obtain ⟨g, iso, base, lift, code, image, relation, recover, inj, _⟩ :=
    HilbertGlobalData.jointClassifier189 F U refs H u families α field rep r valid orbit D ok charts w
  let A := (H.classify (F.π ≫ F.t)).symm ⟨g, base⟩
  have eq : (H.classify _ A).val = g := by
    unfold A
    rw [Equiv.apply_symm_apply]
  have decoded (x : AllFibrePoints189 F) :
      w.decode (code x) = H.fibre A (chartImage U (F.π ≫ F.t) (lift x)) := by
    apply (H.classify _).injective
    apply Subtype.ext
    rw [recover x, H.naturality, eq, image x]
  refine ⟨g, iso, base, lift, code, image, relation, recover, A, eq, decoded, ?_, ?_⟩
  · intro x y h
    apply inj
    change H.fibre A (chartImage U (F.π ≫ F.t) (lift x)) =
      H.fibre A (chartImage U (F.π ≫ F.t) (lift y)) at h
    rw [← decoded x, ← decoded y] at h
    exact congrArg (H.classify _) h
  · intro xs
    rw [List.map_map]
    exact congrArg (fun f => xs.map f) (funext decoded)

#print axioms HilbertGlobalData.jointDecodedFamily473
end Q473Plus.Effect.Payload
