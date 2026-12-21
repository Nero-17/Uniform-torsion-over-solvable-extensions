import Mathlib.AlgebraicGeometry.Pullbacks

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Plus.Cad
universe u

theorem tower473_overlap_point
    {T U V X D : Scheme.{u}} (i : U ⟶ X) (j : V ⟶ X)
    (f : U ⟶ D) (g : V ⟶ D)
    (agree : pullback.fst i j ≫ f = pullback.snd i j ≫ g)
    (p : T ⟶ X) (a : T ⟶ U) (b : T ⟶ V)
    (ha : a ≫ i = p) (hb : b ≫ j = p) :
    (∃ w : T ⟶ pullback i j, w ≫ pullback.fst i j = a ∧
      w ≫ pullback.snd i j = b) ∧ a ≫ f = b ≫ g := by
  let w : T ⟶ pullback i j := pullback.lift a b (ha.trans hb.symm)
  have h₁ : w ≫ pullback.fst i j = a := by simp [w]
  have h₂ : w ≫ pullback.snd i j = b := by simp [w]
  refine ⟨⟨w, h₁, h₂⟩, ?_⟩
  have eq := congrArg (fun t : pullback i j ⟶ D => w ≫ t) agree
  simpa only [← Category.assoc, h₁, h₂] using eq

end Q473Plus.Cad
