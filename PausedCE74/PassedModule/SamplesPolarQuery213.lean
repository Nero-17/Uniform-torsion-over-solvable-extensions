import SamplesPolarCover212
import SamplesScanWords206

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open Q473Plus.HilbertConeGraph
theorem HilbertPolarGeometry.query213 {K L : Type} [Field K] [NumberField K] [Algebra K ℂ] [Encodable K] [DecidableEq K] [Field L] [IsAlgClosed L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertPolarGeometry (L := L) H u U p families r valid orbit D)
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    (source : ∀ z x, Joint.relation D.2.2.2 (id : K → K) (z : Fin n → L) x →
      Query.holds (id : K → K) valid z)
    (target : ∀ z x, Joint.relation D.2.2.2 (id : K → K) (z : Fin n → L) x →
      D.2.2.1.holds (id : K → K) x)
    (full : ∀ z : Fin n → L, Query.holds (id : K → K) valid z →
      ∃ x, Joint.relation D.2.2.2 (id : K → K) z x)
    (single : ∀ z x y, Joint.relation D.2.2.2 (id : K → K) (z : Fin n → L) x →
      Joint.relation D.2.2.2 (id : K → K) z y → x = y)
    (transport : ∀ z t x, Joint.relation D.2.2.2 (id : K → K) (z : Fin n → L) x →
      Query.holds (id : K → K) orbit (Sum.elim z t) →
      Joint.relation D.2.2.2 (id : K → K) t x)
    (fiber : ∀ z t x, Joint.relation D.2.2.2 (id : K → K) (z : Fin n → L) x →
      Joint.relation D.2.2.2 (id : K → K) t x →
      Query.holds (id : K → K) orbit (Sum.elim z t)) :
    Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit D)
      (Empty.elim : Empty → ℂ) := by
  have sem : Query.holds (id : K → K) (Query.orbitSentence 1 valid orbit D)
      (Empty.elim : Empty → L) := by
    apply (Query.orbitSentence_spec (id : K → K) 1 valid orbit D (Empty.elim : Empty → L)).mpr
    refine ⟨source,target,full,?_,single,?_,?_⟩
    · intro x hx
      obtain ⟨z,_,hz⟩ := HilbertPolarGeometry.covered212 H u U p families r valid orbit D w x hx
      exact ⟨z,hz⟩
    · intro _ _ _ hz ht
      exact transport _ _ _ hz ht
    · intro _ _ _ hz ht
      exact fiber _ _ _ hz ht
  have ok := (fieldDecision_correct (Ω := L) decideAtlas α field rep decideAtlas_correct
    (Query.orbitSentence 1 valid orbit D)).mpr sem
  exact (fieldDecision_correct (Ω := ℂ) decideAtlas α field rep decideAtlas_correct
    (Query.orbitSentence 1 valid orbit D)).mp ok

#print axioms HilbertPolarGeometry.query213
end Q473Plus.Effect.Payload
