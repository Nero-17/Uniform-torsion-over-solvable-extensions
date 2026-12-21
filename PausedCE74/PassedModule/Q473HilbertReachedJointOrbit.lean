import Q473HilbertReachedClassifies
import Q473HilbertJointFrameOrbit
import Q473HilbertJointDirectFrames
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_reached_joint_orbit473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ambient : ℕ)
    (w : HilbertEmbeddedCones (L := ℂ) H u U p families ambient valid orbit D)
    (matrix : ∀ (x : Fin n → ℂ) (t : Fin D.1 → ℂ),
      Joint.relation D.2.2.2 (id : K → K) x t ↔
      ∃ a : hilbertChartPoints U p ℂ,
        (HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a = t ∧
        ∃ A B : Matrix (Fin ambient) (Fin ambient) ℂ, A * B = 1 ∧ B * A = 1 ∧
          hilbertConeTransport (hilbertFrameCode w.code) A
            (HilbertConeEncode.f (w.cones (H.classify _ (H.fibre (families a.1) a.2)))
              w.code (w.framed _) (LinearEquiv.refl ℂ _)) x)
    (separate : ∀ a b : hilbertChartPoints U p ℂ,
      chartImage U p a = chartImage U p b ↔
      H.classify _ (H.fibre (families a.1) a.2) = H.classify _ (H.fibre (families b.1) b.2))
    (codes : ∀ x : Fin n → ℂ, Query.holds (id : K → K) valid x →
      ∃ s, w.reachedCode473 s = x)
    (surj : Function.Surjective (fun a : hilbertChartPoints U p ℂ =>
      H.classify _ (H.fibre (families a.1) a.2)))
    (legal : ∀ y : markedPoints p ℂ, D.2.2.1.holds (id : K → K)
      ((HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).encode y))
    (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
    :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧
      g ≫ q = p ∧ Function.Bijective g ∧
      (∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Bijective (fun x : Spec (.of F) ⟶ X => x ≫ g)) ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L]
        (w : HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D),
        ∃ frame : hilbertChartPoints U p L → ((Fin ambient → L) ≃ₗ[L] (Fin ambient → L)),
          let y := fun a : hilbertChartPoints U p L => H.classify _ (H.fibre (families a.1) a.2)
          let f := fun t => HilbertConeEncode.f (w.cones t) w.code (w.framed t)
          (∀ a, (chartImage U p a).val ≫ g = (y a).val ∧
            Joint.relation D.2.2.2 (id : K → K) (f (y a) (frame a))
              ((HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a) ∧
            Query.holds (id : K → K) valid (f (y a) (frame a))) ∧
          (∀ a b, Query.holds (id : K → K) orbit
              (Sum.elim (f (y a) (frame a)) (f (y b) (frame b))) ↔
            (chartImage U p a).val ≫ g = (chartImage U p b).val ≫ g) := by
  have classifies := w.reachedClassifies473 matrix separate codes surj legal
  have correct := fieldDecision_correct (Ω := ℂ) decideAtlas α field rep decideAtlas_correct
  have ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true :=
    (correct (Query.orbitSentence 1 valid orbit D)).mpr classifies
  exact hilbert_joint_frame_orbit473 U p q H u families α field rep valid orbit D ok ambient embedded

#print axioms hilbert_reached_joint_orbit473
end Q473Plus.Effect.Payload
