import AtlasDimensionDomain
import CommonComplexSource
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Atlas Atlas.Query
variable {K : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4200

attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg


theorem jointFullHit [Algebra K ℂ] {a : Ranked K} {n b m : ℕ}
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
    (refs : SchemeCitations) (ref : SimmonsTowsner (AlgebraicClosure K))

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
    HitPowerData a := by
  classical

  haveI := markedPair_domain π g j (E j.val) (patch j.val)
  obtain ⟨u,w,hu,hw,k,hne⟩ := markedPair_of_positive π g j (E j.val) (patch j.val) pos
  obtain ⟨c,z,T,eq,extend⟩ := complexExtend π g (Equiv.refl _) E K complexRef patch j.val ⟨u,hu⟩
  obtain ⟨d,f,v,model,hv,ok,sections⟩ := sectionData c z T eq
  let V := Fin.append v (Fin.append u w)
  let i := (Fin.castAdd (b+b) : Fin d → Fin (d+(b+b)))
  let l := Fin.natAdd d ∘ (Fin.castAdd b : Fin b → Fin (b+b))
  let r' := Fin.natAdd d ∘ (Fin.natAdd b : Fin b → Fin (b+b))
  have vi : V ∘ i = v := by funext x; simp [V,i]
  have vl : V ∘ l = u := by funext x; simp [V,l]
  have vr : V ∘ r' = w := by funext x; simp only [V,r',Function.comp_apply,Fin.append_right]
  have hV : V ∘ (i ∘ f) = z := by rw [← Function.comp_assoc, vi,hv]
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
  refine presentedPositiveHit (model.rename i) V ((holds_rename id i model V).mpr (vi.symm ▸ ok))
    S j.val G B D sm pr l r' k points P (E j.val) (eqS j.val) r full rel σ inj C base x hx hp refs ref ?_
  intro L nf fin dec enc y check
  have ok' := (holds_rename id i model (fun a => (y a : AlgebraicClosure K))).mp check.1
  have sections' := sections L (y ∘ i) ok'
  have heq : (fun a => (S a).map (specializeGraphParameter y)) =
      (fun a => (T a).map (specializeGraphParameter ((y ∘ i) ∘ f))) := by
    funext a
    exact specializeGraphParameter_relabel_list (i ∘ f) y (T a)
  dsimp only at sections'
  rw [← heq] at sections'
  obtain ⟨α,gen⟩ := Field.exists_primitive_element ℚ L
  obtain ⟨field,hf⟩ := Payload.fieldCode α gen _ rfl
  obtain ⟨_,t,pass⟩ := (certifiedProjective_check S G B D ref (fieldDecision decideAtlas α field hf)
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) j.val y check.2.1).mp check.2.2
  obtain ⟨_,smooth,proper,closed,patches⟩ := equation_atlas_checked _ ref
    (fieldDecision_correct decideAtlas α field hf decideAtlas_correct) _ t pass
  refine ⟨empty _,?_⟩
  intro dim pos hdim integ
  exact @sections' dim pos hdim integ smooth proper closed patches
#print axioms jointFullHit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

