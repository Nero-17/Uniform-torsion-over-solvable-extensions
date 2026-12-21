import Q473HilbertJointDirectFrames
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_frame_orbit473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
          let y := fun a : hilbertChartPoints U p L => H.classify _ (H.fibre (families a.1) a.2)
          let f := fun t => HilbertConeEncode.f (w.cones t) w.code (w.framed t)
          (∀ a, (chartImage U p a).val ≫ g = (y a).val ∧
            Joint.relation D.2.2.2 (id : K → K) (f (y a) (frame a))
              ((HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a) ∧
            Query.holds (id : K → K) valid (f (y a) (frame a))) ∧
          (∀ a b, Query.holds (id : K → K) orbit
              (Sum.elim (f (y a) (frame a)) (f (y b) (frame b))) ↔
            (chartImage U p a).val ≫ g = (chartImage U p b).val ≫ g) := by
  obtain ⟨g, ⟨hg, hp, bij, geo, witnesses⟩, _⟩ :=
    hilbert_joint_direct_frames473 U p q H u families α field rep valid orbit D ok ambient embedded
  refine ⟨g, ⟨hg, hp, bij, geo, ?_⟩, ?_⟩
  · intro L _ _ _ w
    obtain ⟨frame, data⟩ := witnesses L w
    let y := fun a : hilbertChartPoints U p L => H.classify _ (H.fibre (families a.1) a.2)
    let f := fun t => HilbertConeEncode.f (w.cones t) w.code (w.framed t)
    let act : ∀ t, HilbertFrameAction (id : K → K) orbit (f t) := fun t =>
      ⟨w.I, w.arity, w.cones t, w.admissible, w.code,
        HilbertConeEncode.rep (w.cones t) w.code (w.framed t), w.test⟩
    refine ⟨frame, ?_⟩
    constructor
    · intro a
      exact ⟨(data a).1, (data a).2, w.legal ⟨_, w.framed (y a) (frame a)⟩⟩
    · intro a b
      change Query.holds (id : K → K) orbit
          (Sum.elim (f (y a) (frame a)) (f (y b) (frame b))) ↔
        (chartImage U p a).val ≫ g = (chartImage U p b).val ≫ g
      have eq (c : hilbertChartPoints U p L) : (chartImage U p c).val ≫ g = (y c).val :=
        (data c).1
      rw [eq a, eq b]
      constructor
      · intro h
        obtain ⟨e,he⟩ := (act (y a)).reflect (frame a) _ h
        exact congrArg Subtype.val
          (hilbertSeparateCones (V := fun _ : markedPoints q L => Fin ambient → L)
            w.cones w.classify (y a) (y b) ((frame a).trans e) (frame b)
            (congrArg Subtype.val (w.code.injective he)))
      · intro h
        have hy : y a = y b := Subtype.ext h
        rw [hy]
        exact (act (y b)).action.1 (frame a) (frame b)
  · rintro h ⟨hh, hb, hi, he, _⟩
    apply U.hom_ext
    intro i
    rw [hh, hg]

#print axioms hilbert_joint_frame_orbit473
end Q473Plus.Effect.Payload
