import Mathlib
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Cartier473

theorem comap_support12 {X Y : Scheme.{0}} (H : Y.IdealSheafData) (f : X ⟶ Y) :
    ((H.comap f).support : Set X) = f ⁻¹' (H.support : Set Y) := by
  rw [H.support_comap f, TopologicalSpace.Closeds.coe_preimage]

theorem fiber_support12 {X Y S P : Scheme.{0}} (p : X ⟶ S) (b : Y ⟶ S)
    (j : X ⟶ P) (H : P.IdealSheafData) :
    ((H.comap (pullback.fst p b ≫ j)).support : Set ↥(pullback p b : Scheme.{0})) =
      (pullback.fst p b) ⁻¹' ((H.comap j).support : Set X) := by
  rw [H.comap_comp, comap_support12 (H.comap j)]

theorem fiber_support_subset12 {X Y S P : Scheme.{0}} (p : X ⟶ S) (b : Y ⟶ S)
    (j : X ⟶ P) (H : P.IdealSheafData) :
    (pullback.fst p b) ⁻¹' ((H.comap j).support : Set X) ⊆
      ((H.comap (pullback.fst p b ≫ j)).support : Set ↥(pullback p b : Scheme.{0})) :=
  (fiber_support12 p b j H).symm.subset

end Cartier473
