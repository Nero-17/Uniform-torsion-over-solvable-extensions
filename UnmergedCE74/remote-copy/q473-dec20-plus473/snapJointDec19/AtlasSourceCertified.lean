import CommonCertifiedHit
import AtlasSourceEncode
import AtlasSourceExtend
import AtlasCertifiedParam
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg

theorem sourceCertifiedHit [Algebra K ℂ] {a : Ranked K} {n : ℕ}
    {c b m : ℕ} (model : Query K (Fin c)) (z : Fin c → ℂ) (ok : Query.holds id model z)
    (T : Fin b → List (Formula K (Fin b ⊕ Fin c))) (j : Fin b)
    (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin c))
    (B : ∀ j, Fin (T j).length → Fin (T j).length → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (D : ∀ j, Fin b → Fin (T j).length → Formula K (Fin b ⊕ Fin c))
    (smoothOK : Query.holds id (liveJacobianParam T G B D) z)
    (projectiveOK : Query.holds id (projectiveParam T j) z)
    (P : List (Formula K (Fin m)))
    [IsDomain (affineEquations ((T j).map (specializeGraphParameter z)))]
    {A F : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Field F] [Algebra A F]
    [Algebra ℂ F] [IsScalarTower ℂ A F] [IsFractionRing A F]
    (r : Fin m → A) (full : Algebra.adjoin ℂ (Set.range r) = ⊤)
    (rel : relations r (baseEquations ℂ P))
    (σ : affineEquations ((T j).map (specializeGraphParameter z)) →ₐ[ℂ] F)
    (inj : Function.Injective σ)
    (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (x : Fin m → C.R) (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (hp : relations x P)
    (refs : SchemeCitations) (ref : SimmonsTowsner (AlgebraicClosure K))
    (realize : ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
      [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin c → L),
      Query.holds id (.both model (.both (liveJacobianParam T G B D) (projectiveParam T j)))
        (fun i => (y i : AlgebraicClosure K)) →
      let H := fun k => (T k).map (specializeGraphParameter y)
      emptyLogReference (equationBase H) ∧
          ∃ dim : ℕ, 0 < dim ∧ topologicalKrullDim (equationTarget H) = dim ∧
            ∀ [inst : IsIntegral (equationTarget H)], NegativeSectionProof (equationBase H) dim) :
    HitPowerData a := by
  classical
  obtain ⟨h,_,lift⟩ := sourceExtend P r full rel (T j) z σ inj
  obtain ⟨d,y,w,hw⟩ := sourceEncode (K:=K) r full h
  let i : Fin c → Fin (c+d) := Fin.castAdd d
  let v := Fin.append z y
  have hi : v ∘ i = z := by funext k; simp [v,i]
  let f := sourceRelabel (m:=m) (Fin.natAdd c) w
  have hf : chartExpression r (tensorFormula v f) = h := by
    have hy : v ∘ Fin.natAdd c = y := by funext k; simp [v]
    rw [show f = sourceRelabel (m:=m) (Fin.natAdd c) w from rfl,
      tensorFormula_sourceRelabel,hy]
    exact hw
  obtain ⟨t,ht⟩ := lift (c+d) i v hi f hf
  let M := Query.both model (.both (liveJacobianParam T G B D) (projectiveParam T j))
  have hm : Query.holds id (M.rename i) v := by
    rw [holds_rename,hi]
    exact ⟨ok,smoothOK,projectiveOK⟩
  let E := (T j).map (fun p => p.relabel (Sum.map id i))
  haveI : IsDomain (affineEquations (E.map (specializeGraphParameter v))) := by
    unfold E
    rw [specializeGraphParameter_relabel_list,hi]
    infer_instance
  refine affineCheckedHit (M.rename i) v hm E P f t ht C base x hx hp refs ?_
  intro L nf fin dec enc u check
  have hcheck := (holds_rename id i M (fun k => (u k : AlgebraicClosure K))).mp check
  let y := u ∘ i
  have rest := realize L y hcheck
  obtain ⟨α,gen⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨field,hf⟩ := Payload.fieldCode α gen _ rfl
  obtain ⟨_,ticket,pass⟩ := (certifiedProjective_check T G B D ref (fieldDecision decideAtlas α field hf)
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) j y hcheck.2.1).mp hcheck.2.2
  refine ⟨_,j,α,field,hf,ticket,pass,?_,rest⟩
  unfold E
  rw [specializeGraphParameter_relabel_list]
#print axioms sourceCertifiedHit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
