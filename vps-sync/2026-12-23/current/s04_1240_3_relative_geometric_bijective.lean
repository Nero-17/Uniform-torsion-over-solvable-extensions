import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.RelativeGeometric1240
noncomputable section
universe v
variable {X Y S U : Scheme.{v}} (f : X ⟶ Y) (π : Y ⟶ S)

def changeMap (u : U ⟶ S) : pullback (f ≫ π) u ⟶ pullback π u :=
  pullback.lift (pullback.fst (f ≫ π) u ≫ f) (pullback.snd (f ≫ π) u)
    (by rw [Category.assoc, pullback.condition])

theorem absolute_and_change
    (points : ∀ (L : Type v) [Field L] [IsAlgClosed L] (s : Spec (.of L) ⟶ S),
      Function.Bijective (fun g : {g : Spec (.of L) ⟶ X // g ≫ f ≫ π = s} =>
        (⟨g.val ≫ f, by rw [Category.assoc, g.property]⟩ :
          {g : Spec (.of L) ⟶ Y // g ≫ π = s}))) :
    (∀ (L : Type v) [Field L] [IsAlgClosed L],
      Function.Bijective (fun g : Spec (.of L) ⟶ X => g ≫ f)) ∧
    (∀ {U : Scheme.{v}} (u : U ⟶ S) (L : Type v) [Field L] [IsAlgClosed L],
      Function.Bijective (fun g : Spec (.of L) ⟶ pullback (f ≫ π) u =>
        g ≫ changeMap f π u)) := by
  have absBij (L : Type v) [Field L] [IsAlgClosed L] :
      Function.Bijective (fun g : Spec (.of L) ⟶ X => g ≫ f) := by
    constructor
    · intro a b e
      change a ≫ f = b ≫ f at e
      have hb : b ≫ f ≫ π = a ≫ f ≫ π := by rw [← Category.assoc, ← e, Category.assoc]
      exact congrArg Subtype.val ((points L (a ≫ f ≫ π)).1
        (a₁ := ⟨a,rfl⟩) (a₂ := ⟨b,hb⟩) (Subtype.ext e))
    · intro y
      obtain ⟨g,hg⟩ := (points L (y ≫ π)).2 ⟨y,rfl⟩
      exact ⟨g.val, congrArg Subtype.val hg⟩
  refine ⟨absBij, ?_⟩
  intro U u L _ _
  constructor
  · intro a b hab
    change a ≫ changeMap f π u = b ≫ changeMap f π u at hab
    apply pullback.hom_ext
    · apply (absBij L).1
      simpa only [Category.assoc, changeMap, pullback.lift_fst] using
        congrArg (fun k => k ≫ pullback.fst π u) hab
    · simpa only [Category.assoc, changeMap, pullback.lift_snd] using
        congrArg (fun k => k ≫ pullback.snd π u) hab
  · intro y
    obtain ⟨x, hx⟩ := (absBij L).2 (y ≫ pullback.fst π u)
    change x ≫ f = y ≫ pullback.fst π u at hx
    have hc : x ≫ f ≫ π = (y ≫ pullback.snd π u) ≫ u := by
      rw [← Category.assoc, hx, Category.assoc, pullback.condition, Category.assoc]
    refine ⟨pullback.lift x (y ≫ pullback.snd π u) hc, ?_⟩
    apply pullback.hom_ext
    · simp only [changeMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hx]
    · simp only [changeMap, Category.assoc, pullback.lift_snd]

end
end Q473.RelativeGeometric1240
