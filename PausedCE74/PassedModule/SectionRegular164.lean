import ResidueCartier158
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Cartier473
set_option backward.isDefEq.respectTransparency.types false in
theorem sectionRegular164 {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X]
    (I : X.IdealSheafData) (W : X.affineOpens) (s : Γ(X,W.1))
    (eq : I.ideal W = Ideal.span {s})
    (avoid : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (I.support : Set X)) :
    Function.Injective (fun t : Γ(X,W.1) => s * t) := by
  intro a b h
  apply sub_eq_zero.mp
  have hz : s * (a - b) = 0 := (mul_sub _ _ _).trans (sub_eq_zero.mpr h)
  apply eq_zero_of_basicOpen_eq_bot
  apply le_bot_iff.mp
  intro z hz'
  obtain ⟨y,hy,hyD⟩ := (dense_off_support X I avoid).inter_open_nonempty
    (X.basicOpen (a - b)) (X.basicOpen _).isOpen ⟨z,hz'⟩
  obtain ⟨hyW,hut⟩ := (X.mem_basicOpen'' _ y).mp hy
  have hus := unit_off_support X I W s eq y hyD hyW
  exfalso
  apply (hus.mul hut).ne_zero
  rw [← map_mul, hz, map_zero]
end Cartier473
