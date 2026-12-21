import TateNative48Quotient
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Plus.TateQuotient48

variable {G R : Type} [Group G] [CommRing R] (ρ : G →* (R ≃+* R))

theorem coverFromPoint {S T : Scheme} (p : S ⟶ T) [EffectiveEpi p]
    (f : S ⟶ Spec (CommRingCat.of R))
    (overlap : pullback.fst p p ≫ f ≫ quotientArrow ρ =
      pullback.snd p p ≫ f ≫ quotientArrow ρ) :
    ∃ y : T ⟶ Spec (CommRingCat.of ↥(invariants ρ)),
      (∀ g : G, p ≫ y = (f ≫ Spec.map (CommRingCat.ofHom (ρ g).toRingHom)) ≫ quotientArrow ρ) ∧
      ∃! u : S ⟶ pullback (quotientArrow ρ) y,
        u ≫ pullback.fst (quotientArrow ρ) y = f ∧
        u ≫ pullback.snd (quotientArrow ρ) y = p := by
  obtain ⟨y, hy, _⟩ := descendPoint ρ p f overlap
  refine ⟨y, ?_, pullback.lift f p hy.symm, ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩, ?_⟩
  · intro g
    rw [Category.assoc, invariantArrow, hy]
  · intro u hu
    apply pullback.hom_ext
    · exact hu.1.trans (pullback.lift_fst _ _ _).symm
    · exact hu.2.trans (pullback.lift_snd _ _ _).symm

theorem coverOverlap {T : Scheme} (y : T ⟶ Spec (CommRingCat.of ↥(invariants ρ))) :
    let p := pullback.snd (quotientArrow ρ) y
    let f := pullback.fst (quotientArrow ρ) y
    pullback.fst p p ≫ f ≫ quotientArrow ρ = pullback.snd p p ≫ f ≫ quotientArrow ρ := by
  dsimp only
  rw [pullback.condition, ← Category.assoc, ← Category.assoc, pullback.condition]

end Q473Plus.TateQuotient48
