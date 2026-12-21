import Q473HilbertJointDirectOpen
import Q473HilbertJointFamily
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_open_family473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [Smooth q] (refs : SchemeCitations) [IsSeparated q] [IsSeparated p] [QuasiCompact p] [LocallyOfFiniteType p]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
    :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧
      LocallyQuasiFinite g ∧ IsOpenImmersion g ∧ IsIso g ∧ Function.Bijective g ∧
      (∀ (F : Type) [Field F] [IsAlgClosed F],
        Function.Bijective (fun x : Spec (.of F) ⟶ X => x ≫ g)) ∧
      ∃ hp : g ≫ q = p, ∃ A : H.Family p, (H.classify p).symm ⟨g,hp⟩ = A ∧ (H.classify p A).val = g ∧
        (∀ i, H.pullClass473 A (U.f i) rfl = families i) ∧
        ∀ (L : Type) [Field L] [Algebra K L]
          (w : HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D)
          (a : hilbertChartPoints U p L),
          (H.classify _ (H.fibre A (chartImage U p a))).val = (chartImage U p a).val ≫ g ∧
          ∃ b, Joint.relation D.2.2.2 (id : K → K)
            (HilbertConeEncode.f (w.cones (H.classify _ (H.fibre A (chartImage U p a))))
              w.code (w.framed _) b)
            ((HilbertParameterCode.ofMovingPivot U w.emb w.mono w.chart w.v w.nz w.geom).localCode a) := by
  obtain ⟨g, ⟨hg,hp,bij,geo,A,hA,res,graph⟩, _⟩ := hilbert_joint_family473 U p q H u families
    α field rep valid orbit D ok ambient embedded
  obtain ⟨t,ht,base,_,lq,op,iso⟩ := hilbert_joint_direct_open473 U p q refs H u families
    α field rep valid orbit D ok ambient embedded
  have eq : t = g := by
    apply U.hom_ext
    intro j
    exact (ht j).trans (hg j).symm
  subst t
  have invA : (H.classify p).symm ⟨g,base⟩ = A := by
    apply (H.classify p).injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext hA.symm
  refine ⟨g, ⟨hg,lq,op,iso,bij,geo,base,A,invA,hA,res,graph⟩, ?_⟩
  intro h hh
  apply U.hom_ext
  intro j
  exact (hh.1 j).trans (hg j).symm

end Q473Plus.Effect.Payload
