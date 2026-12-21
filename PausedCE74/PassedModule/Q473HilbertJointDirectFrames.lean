import Q473HilbertJointDirect
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_direct_frames473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
    :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧
      g ≫ q = p ∧ Function.Bijective g ∧
      (∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Bijective (fun x : Spec (.of F) ⟶ X => x ≫ g)) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
        (w : HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D),
        ∃ frame : hilbertChartPoints U p L → ((Fin ambient → L) ≃ₗ[L] (Fin ambient → L)),
          ∀ a, (chartImage U p a).val ≫ g =
              (H.classify _ (H.fibre (families a.1) a.2)).val ∧
            Joint.relation D.2.2.2 (id : K → K)
              (HilbertConeEncode.f (w.cones (H.classify _ (H.fibre (families a.1) a.2)))
                w.code (w.framed _) (frame a))
              ((HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a) := by
  obtain ⟨g, ⟨hg, hp, bij, geo⟩, uniq⟩ :=
    hilbert_joint_direct473 U p q H u families α field rep valid orbit D ok ambient embedded
  refine ⟨g, ⟨hg, hp, bij, geo, ?_⟩, ?_⟩
  · intro L _ _ _ w
    choose frame graph using w.graph
    refine ⟨frame, fun a => ⟨?_, graph a⟩⟩
    change (a.2.val ≫ U.f a.1) ≫ g = _
    rw [Category.assoc, hg]
    exact (H.naturality (families a.1) a.2).symm
  · rintro h ⟨hh, hb, hi, he, _⟩
    exact uniq h ⟨hh, hb, hi, he⟩

#print axioms hilbert_joint_direct_frames473
end Q473Plus.Effect.Payload
