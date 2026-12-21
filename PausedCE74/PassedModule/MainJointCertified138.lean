import CommonCertifiedFamily
import CommonJointFull
import AtlasDimensionDomain
import CommonComplexSource
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg


theorem mainJointCertified138 [Algebra K ℂ] {a : Ranked K} {n b m : ℕ}
    {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective (Fin b))
    [IsClosedImmersion (prod.lift π g)] [Smooth π] [GeometricallyIrreducible π]
    (E : Fin b → List (Formula ℂ (Fin b)))
    (patch : allPatchRelations π g (Equiv.refl _) E) (j : live g)
    (pos : 0 < topologicalKrullDim X)
    (P : List (Formula K (Fin m)))
    {A F : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Field F] [Algebra A F]
    [Algebra ℂ F] [IsScalarTower ℂ A F] [IsFractionRing A F]
    (r : Fin m → A) (full : Algebra.adjoin ℂ (Set.range r) = ⊤)
    (rel : relations r (baseEquations ℂ P))
    (σ : affineEquations (E j.val) →ₐ[ℂ] F)
    (inj : Function.Injective σ)
    (C : SeedAtlas a n)
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (x : Fin m → C.R) (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (hp : relations x P)
    (ref : SimmonsTowsner (AlgebraicClosure K))

    (complexRef : SimmonsTowsner ℂ)
    (empty : ∀ {L : Type} [Field L] [NumberField L] {Y : Scheme.{0}}
      (t : Y ⟶ Spec (CommRingCat.of L)), emptyLogReference t)
    (sectionData : ∀ (c : ℕ) (z : Fin c → ℂ)
      (T : Fin b → List (Formula K (Fin b ⊕ Fin c))),
      (∀ i, (T i).map (specializeGraphParameter z) = E i) →
      ∃ (d : ℕ) (f : Fin c → Fin d) (v : Fin d → ℂ) (model : Query K (Fin d)),
        v ∘ f = z ∧ Query.holds id model v ∧
      ∀ (L : IntermediateField K (AlgebraicClosure K)) [NumberField L]
        [FiniteDimensional K L] [DecidableEq L] [Encodable L] (y : Fin d → L),
        Query.holds id model (fun i => (y i : AlgebraicClosure K)) →
        let H := fun i => (T i).map (specializeGraphParameter (y ∘ f))
        ∀ dim : ℕ, 0 < dim → topologicalKrullDim (equationTarget H) = dim →
          ∀ [inst : IsIntegral (equationTarget H)] [Smooth (equationBase H)]
            [IsProper (equationBase H)]
            [IsClosedImmersion (prod.lift (equationBase H) (equationCoordinates H))],
            allPatchRelations (equationBase H) (equationCoordinates H) (Equiv.refl _) H →
              NegativeSectionProof (equationBase H) dim) :
    CertifiedPowerInput a := by
  classical

  haveI := markedPair_domain π g j (E j.val) (patch j.val)
  obtain ⟨u,w,hu,hw,k,hne⟩ := markedPair_of_positive π g j (E j.val) (patch j.val) pos
  obtain ⟨c,z,T,eq,extend⟩ := complexExtend π g (Equiv.refl _) E K complexRef patch j.val ⟨u,hu⟩
  obtain ⟨d,f,v,model,hv,ok,sections⟩ := sectionData c z T eq
  have source : ∃ t : affineEquations ((T j.val).map (specializeGraphParameter z)) →ₐ[ℂ] F,
      Function.Injective t := by
    rw [eq]
    exact ⟨σ, inj⟩
  obtain ⟨t, ht⟩ := source
  obtain ⟨h, _, lift⟩ := sourceExtend P r full rel (T j.val) z t ht
  obtain ⟨p, y₀, w₀, hw₀⟩ := sourceEncode (K := K) r full h
  let V := Fin.append (Fin.append v (Fin.append u w)) y₀
  let incl := (Fin.castAdd p : Fin (d+(b+b)) → Fin (d+(b+b)+p))
  let i := incl ∘ (Fin.castAdd (b+b) : Fin d → Fin (d+(b+b)))
  let l := incl ∘ Fin.natAdd d ∘ (Fin.castAdd b : Fin b → Fin (b+b))
  let r' := incl ∘ Fin.natAdd d ∘ (Fin.natAdd b : Fin b → Fin (b+b))
  have vi : V ∘ i = v := by funext x; simp [V,i,incl]
  have vl : V ∘ l = u := by funext x; simp [V,l,incl]
  have vr : V ∘ r' = w := by funext x; simp only [V,r',incl,Function.comp_apply,Fin.append_left,Fin.append_right]
  have hV : V ∘ (i ∘ f) = z := by rw [← Function.comp_assoc, vi,hv]
  let den := sourceRelabel (m := m) (Fin.natAdd (d+(b+b))) w₀
  have hden : chartExpression r (tensorFormula V den) = h := by
    have hy : V ∘ Fin.natAdd (d+(b+b)) = y₀ := by funext x; simp [V]
    unfold den
    rw [tensorFormula_sourceRelabel,hy]
    exact hw₀
  obtain ⟨map, hinj⟩ := lift _ (i ∘ f) V hV den hden
  let S := fun a => (T a).map (fun p => p.relabel (Sum.map id (i ∘ f)))
  have eqS (a : Fin b) : (S a).map (specializeGraphParameter V) = E a := by
    unfold S
    rw [specializeGraphParameter_relabel_list,hV,eq]
  have points : Query.holds id (markedPair (S j.val) l r' k) V := by
    have eV : algebraMap ℂ ℂ ∘ V = V := by funext a; rfl
    rw [← eV, markedPair_spec (L := ℂ) (Ω := ℂ),eqS]
    refine ⟨by rw [vl]; exact hu,by rw [vr]; exact hw,?_⟩
    change (V ∘ l) k ≠ (V ∘ r') k
    rwa [vl,vr]
  obtain ⟨G,B,D,sm,pr⟩ := extend _ (i ∘ f) V hV
  haveI : IsDomain (affineEquations ((S j.val).map (specializeGraphParameter V))) := by
    rw [eqS]
    infer_instance
  have modelOK := (holds_rename id i model V).mpr (vi.symm ▸ ok)
  refine .chart n _ b m (.both (model.rename i) (markedPair (S j.val) l r' k)) V
    ⟨modelOK,points⟩ S j.val G B D sm pr P den map hinj C base x hx hp ?_
  intro L nf fin dec enc y check
  obtain ⟨pt₀,pt₁,ne⟩ := (markedPair_spec (Ω := AlgebraicClosure K) (S j.val) l r' k y).mp check.1.2
  have ok' := (holds_rename id i model (fun a => (y a : AlgebraicClosure K))).mp check.1.1
  have sections' := sections L (y ∘ i) ok'
  have heq : (fun a => (S a).map (specializeGraphParameter y)) =
      (fun a => (T a).map (specializeGraphParameter ((y ∘ i) ∘ f))) := by
    funext a
    exact specializeGraphParameter_relabel_list (i ∘ f) y (T a)
  dsimp only at sections'
  rw [← heq] at sections'
  obtain ⟨α,gen⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨field,hf⟩ := Payload.fieldCode α gen _ rfl
  obtain ⟨hj,t,pass⟩ := (certifiedProjective_check S G B D ref (fieldDecision decideAtlas α field hf)
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) j.val y check.2.1).mp check.2.2
  obtain ⟨_,smooth,proper,closed,patches⟩ := equation_atlas_checked _ ref
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) _ t pass
  obtain ⟨dim,positive,hdim⟩ := markedPair_dimension (fieldDecision decideAtlas α field hf)
    ref (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) _ t pass j.val hj
    (y ∘ l) (y ∘ r') pt₀ pt₁ k ne
  refine ⟨empty _,dim,positive,hdim,?_⟩
  intro integ
  exact @sections' dim positive hdim integ smooth proper closed patches
#print axioms mainJointCertified138
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

