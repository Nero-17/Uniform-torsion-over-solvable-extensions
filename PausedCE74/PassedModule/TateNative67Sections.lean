import TateNative58Local
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Plus.TateQuotient48

variable {G R : Type} [Group G] [CommRing R] (ρ : G →* (R ≃+* R))

theorem coverFromSections67 {S T : Scheme} (p : S ⟶ T) [EffectiveEpi p]
    (f : S ⟶ Spec (CommRingCat.of R))
    {I : Type} (V : I → Scheme) (a : ∀ i, V i ⟶ pullback p p)
    (U : (pullback p p).OpenCover)
    (refineCover : ∀ i, ∃ j, ∃ r : U.X i ⟶ V j, r ≫ a j = U.f i)
    (changeFrame : ∀ i, ∃ g : G, a i ≫ pullback.fst p p ≫ f ≫
      Spec.map (CommRingCat.ofHom (ρ g).toRingHom) = a i ≫ pullback.snd p p ≫ f) :
    ∃ y : T ⟶ Spec (CommRingCat.of ↥(invariants ρ)),
      (∀ g : G, p ≫ y = (f ≫ Spec.map (CommRingCat.ofHom (ρ g).toRingHom)) ≫ quotientArrow ρ) ∧
      ∃! u : S ⟶ pullback (quotientArrow ρ) y,
        u ≫ pullback.fst (quotientArrow ρ) y = f ∧
        u ≫ pullback.snd (quotientArrow ρ) y = p := by
  refine coverFromLocalChanges58 ρ p f V a ?_ changeFrame
  intro u v h
  apply U.hom_ext
  intro i
  obtain ⟨j, r, hr⟩ := refineCover i
  rw [← hr, Category.assoc, Category.assoc, h j]

theorem pullbackSection67 {S T X : Scheme} (p : S ⟶ T) (s : T ⟶ S) (hs : s ≫ p = 𝟙 T)
    (f : S ⟶ X) (hf : pullback.fst p p ≫ f = pullback.snd p p ≫ f) :
    (p ≫ s ≫ f = f) ∧ ∀ s' : T ⟶ S, s' ≫ p = 𝟙 T → s' ≫ f = s ≫ f := by
  have h : (p ≫ s) ≫ p = (𝟙 S) ≫ p := by
    rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
  have he := congrArg (fun k => pullback.lift (p ≫ s) (𝟙 S) h ≫ k) hf
  have fac : p ≫ s ≫ f = f := by
    simpa only [← Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp] using he
  refine ⟨fac, ?_⟩
  intro s' hs'
  exact (congrArg (fun z => s' ≫ z) fac.symm).trans (by rw [← Category.assoc, hs', Category.id_comp])

end Q473Plus.TateQuotient48
