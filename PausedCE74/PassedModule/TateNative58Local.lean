import TateNative48Cover
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Plus.TateQuotient48

variable {G R : Type} [Group G] [CommRing R] (ρ : G →* (R ≃+* R))

theorem coverFromLocalChanges58 {S T : Scheme} (p : S ⟶ T) [EffectiveEpi p]
    (f : S ⟶ Spec (CommRingCat.of R))
    {I : Type} (V : I → Scheme) (a : ∀ i, V i ⟶ pullback p p)
    (joint : ∀ u v : pullback p p ⟶ Spec (CommRingCat.of ↥(invariants ρ)),
      (∀ i, a i ≫ u = a i ≫ v) → u = v)
    (changeFrame : ∀ i, ∃ g : G, a i ≫ pullback.fst p p ≫ f ≫
      Spec.map (CommRingCat.ofHom (ρ g).toRingHom) = a i ≫ pullback.snd p p ≫ f) :
    ∃ y : T ⟶ Spec (CommRingCat.of ↥(invariants ρ)),
      (∀ g : G, p ≫ y = (f ≫ Spec.map (CommRingCat.ofHom (ρ g).toRingHom)) ≫ quotientArrow ρ) ∧
      ∃! u : S ⟶ pullback (quotientArrow ρ) y,
        u ≫ pullback.fst (quotientArrow ρ) y = f ∧
        u ≫ pullback.snd (quotientArrow ρ) y = p := by
  apply coverFromPoint ρ p f
  apply joint
  intro i
  obtain ⟨g, hg⟩ := changeFrame i
  have eq := congrArg (fun u => u ≫ quotientArrow ρ) hg
  simpa only [Category.assoc, invariantArrow] using eq

end Q473Plus.TateQuotient48
