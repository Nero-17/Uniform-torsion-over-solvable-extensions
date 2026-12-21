import Q473HilbertJointDirect
import Q473HilbertGlobalFibre
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_family473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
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
      ∃ A : H.Family p, (H.classify p A).val = g ∧
        (∀ i, H.pullClass473 A (U.f i) rfl = families i) ∧
        ∀ (L : Type) [Field L] [Algebra K L]
          (w : HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D)
          (a : hilbertChartPoints U p L),
          (H.classify _ (H.fibre A (chartImage U p a))).val = (chartImage U p a).val ≫ g ∧
          ∃ b, Joint.relation D.2.2.2 (id : K → K)
            (HilbertConeEncode.f (w.cones (H.classify _ (H.fibre A (chartImage U p a))))
              w.code (w.framed _) b)
            ((HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a) := by
  obtain ⟨g, ⟨hg,hp,bij,geo⟩,uniq⟩ := hilbert_joint_direct473 U p q H u families α field rep
    valid orbit D ok ambient embedded
  let A : H.Family p := (H.classify p).symm ⟨g,hp⟩
  have hA : (H.classify p A).val = g := by
    dsimp only [A]
    rw [Equiv.apply_symm_apply]
  have res : ∀ i, H.pullClass473 A (U.f i) rfl = families i := by
    intro i
    apply (H.classify _).injective
    apply Subtype.ext
    rw [H.pullClass473_val, hA]
    exact hg i
  refine ⟨g, ⟨hg,hp,bij,geo,A,hA,res,?_⟩, ?_⟩
  · intro L _ _ w a
    refine ⟨?_, w.globalGraph473 A res a⟩
    rw [H.naturality, hA]
  · intro t ht
    exact uniq t ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩

end Q473Plus.Effect.Payload
