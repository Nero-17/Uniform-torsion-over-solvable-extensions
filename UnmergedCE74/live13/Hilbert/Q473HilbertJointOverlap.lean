import HilbertPointEquality
import HilbertOverlap
import HilbertGlue
import HilbertEmbeddedCones
namespace Q473Plus.Effect.Payload
open TopologicalSpace CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
theorem hilbert_joint_overlap_glued473 {K : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K]
    {X Y : Scheme.{0}} [IsReduced X] 
    (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))
    [IsSeparated q]
    
    {Z : Scheme.{0}} (H : FineHilbertRepresentation q) (u : Z ⟶ Y)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n) (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (ambient : ℕ) (embedded : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra K L],
      Nonempty (HilbertEmbeddedCones (L := L) H u U p families ambient valid orbit D))
    :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p := by
  let f := H.maps U p families
  have base : ∀ i, f i ≫ q = U.f i ≫ p := H.maps_base U p families
  refine hilbert_glue_over U p q f ?_ base
  intro i j
  letI := hilbert_overlap_reduced U i j
  refine hilbertPointEquality q _ _ ?_ ?_
  · rw [Category.assoc, Category.assoc, base, base, ← Category.assoc,
      pullback.condition, Category.assoc]
  intro F _ _ x
  let a := x ≫ pullback.fst (U.f i) (U.f j)
  let b := x ≫ pullback.snd (U.f i) (U.f j)
  have e : a ≫ U.f i = b ≫ U.f j := by
    simp only [a,b,Category.assoc,pullback.condition]
  let r := a ≫ U.f i ≫ p
  letI := (Spec.preimage r).hom.toAlgebra
  have h : r = Spec.map (CommRingCat.ofHom (algebraMap K F)) :=
    (Spec.map_preimage r).symm
  have h' : b ≫ U.f j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K F)) := by
    rw [← Category.assoc,← e,Category.assoc]
    exact h
  let c : hilbertChartPoints U p F := ⟨i,a,h⟩
  let d : hilbertChartPoints U p F := ⟨j,b,h'⟩
  obtain ⟨w⟩ := embedded F
  obtain ⟨t⟩ := HilbertEmbeddedCones.interpret H u U p families ambient valid orbit D α field rep ok w
  letI := t.groupW
  letI := t.moduleW
  letI := t.groupV
  letI := t.moduleV
  have check := (Query.orbitSentence_spec (id : K → K) 1 valid orbit D
    (Empty.elim : Empty → F)).mp
    ((fieldDecision_correct (Ω := F) decideAtlas α field rep decideAtlas_correct
      (Query.orbitSentence 1 valid orbit D)).mp ok)
  have eq : chartImage U p c = chartImage U p d := Subtype.ext e
  have rel := t.rel c
  rw [eq] at rel
  have same := check.fiber _ _ _ rel (t.rel d)
  obtain ⟨y,s,hs,hy⟩ := t.evaluation c
  obtain ⟨z,v,hv,hz⟩ := t.evaluation d
  rw [← hs] at same
  obtain ⟨m,hm⟩ := t.reflect y s (t.data d) same
  have yz : y = z := t.forget y z (s.trans m) v (hm.trans hv.symm)
  rw [← Category.assoc,← Category.assoc]
  exact hy.trans ((congrArg Subtype.val yz).trans hz.symm)

#print axioms hilbert_joint_overlap_glued473
end Q473Plus.Effect.Payload

