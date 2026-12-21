import OpenGlue135
import Thickening135
open AlgebraicGeometry CategoryTheory
namespace Cartier473

set_option backward.isDefEq.respectTransparency false in
theorem thickGlue135 {X : Scheme.{0}} (I : X.IdealSheafData) (n : ℕ)
    {ι : Type} (U : ι → X.affineOpens) :
    let Y := (I ^ n).subscheme
    let V := fun j => (I ^ n).subschemeι ⁻¹ᵁ (U j).1
    ∃ e : ∀ j, (Γ(X,(U j).1) ⧸ (I.ideal (U j)) ^ n) ≃+* Γ(Y,V j),
      (∀ j x, e j (Ideal.Quotient.mk ((I.ideal (U j)) ^ n) x) =
        ((I ^ n).subschemeι.app (U j).1).hom x) ∧
      ∀ (W : Y.Opens) (sub : ∀ j, V j ≤ W), W ≤ iSup V →
      ∀ s : ∀ j, Γ(X,(U j).1) ⧸ (I.ideal (U j)) ^ n,
      (∀ j k,
        (Y.presheaf.map (homOfLE (show V j ⊓ V k ≤ V j from inf_le_left)).op).hom (e j (s j)) =
        (Y.presheaf.map (homOfLE (show V j ⊓ V k ≤ V k from inf_le_right)).op).hom (e k (s k))) →
      ∃! a : Γ(Y,W), ∀ j, (Y.presheaf.map (homOfLE (sub j)).op).hom a = e j (s j) := by
  intro Y V
  choose e he using fun j => thickening135 I n (U j)
  refine ⟨e, he, ?_⟩
  intro W sub cov s compat
  exact openGlue135 W V sub cov (fun j => e j (s j)) compat
end Cartier473
