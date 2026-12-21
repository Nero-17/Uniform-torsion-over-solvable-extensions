import PullRestriction178
open AlgebraicGeometry CategoryTheory
namespace Cartier473
variable {X Y : Scheme.{0}} (g : Y ⟶ X) (U : X.Opens) (V : Y.Opens)
    (h : V ≤ g ⁻¹ᵁ U) (s : Γ(X,U)) (W : Y.Opens) (k : W ≤ V)

theorem appRefine182 :
    (Y.presheaf.map (homOfLE k).op).hom ((g.appLE U V h).hom s) =
      (g.appLE U W (k.trans h)).hom s := by
  have e : g.appLE U V h ≫ Y.presheaf.map (homOfLE k).op = g.appLE U W (k.trans h) := by
    unfold Scheme.Hom.appLE
    rw [Category.assoc, ← Functor.map_comp]
    rfl
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) s

theorem appUnitRefine182 (u : Γ(Y,V)ˣ) :
    (Y.presheaf.map (homOfLE k).op).hom ((u : Γ(Y,V)) * (g.appLE U V h).hom s) =
      (Units.map (Y.presheaf.map (homOfLE k).op).hom.toMonoidHom u : Γ(Y,W)) *
        (g.appLE U W (k.trans h)).hom s := by
  rw [map_mul, appRefine182]
  rfl

theorem appComplement182 (Z : Set X)
    (hs : (X.basicOpen s : Set X) = Zᶜ ∩ (U : Set X)) :
    (Y.basicOpen ((g.appLE U V h).hom s) : Set Y) = (g ⁻¹' Z)ᶜ ∩ (V : Set Y) := by
  rw [pullRestriction178]
  ext y
  change (g y ∈ (X.basicOpen s : Set X) ∧ y ∈ V) ↔ (g y ∉ Z ∧ y ∈ V)
  rw [hs]
  exact ⟨fun hy => ⟨hy.1.1,hy.2⟩,fun hy => ⟨⟨hy.1,h hy.2⟩,hy.2⟩⟩
end Cartier473
