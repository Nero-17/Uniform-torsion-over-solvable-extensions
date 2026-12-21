import ClosedKernelDataNative48
import FixedLabelsNative44
import ActualComponentDimensionNative42

open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open TopologicalSpace Q473.Division Q473.CountBridge
namespace Q473Plus.Lie.Grid.Model

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : Type} [Group G] (B : AbelianVariety k)
    [DistribMulAction G (B.sections (CMBasePoint k))]

theorem actual_closed_frame_native48
    (layers : ∀ D : AbelianVariety k,
      LayerCoordinates 3 (Fin (2*D.dim)) (D.sections (CMBasePoint k)))
    (g : G) (fin : IsOfFinOrder g)
    (f : GroundMap B B)
    (diff : ∀ x, f.app (CMBasePoint k) x = g • x - x)
    (fixed : ∀ v, g • layerPoint (layers B) 1 v = layerPoint (layers B) 1 v) :
    ∀ x : B.sections (CMBasePoint k), g • x = x := by
  have : IsProper B.obj.hom := B.proper
  have : AlgebraicGeometry.IsNoetherian B.obj.left := by
    rw [AlgebraicGeometry.isNoetherian_iff]
    exact ⟨LocallyOfFiniteType.isLocallyNoetherian B.obj.hom,
      QuasiCompact.compactSpace_of_compactSpace B.obj.hom⟩
  have : IrreducibleSpace B.obj.left := abelian_irreducible B
  obtain ⟨K,S,hK,hp,pres,hz,hconn,mem⟩ := closed_kernel_data48 f
  obtain ⟨D,j,hj,hr,hs⟩ := closedFieldSubgroup B S
    (connectedComponentIn K (fixedPoint48 B 0)) hz hconn mem
  have eq (x : B.sections (CMBasePoint k)) : fixedPoint48 B x ∈ K ↔ g • x = x := by
    rw [hp]
    change f.app (CMBasePoint k) x = 0 ↔ _
    rw [diff, sub_eq_zero]
  have act (x y : B.sections (CMBasePoint k)) :
      (groupTranslation B x).hom.left (fixedPoint48 B y) = fixedPoint48 B (y+x) :=
    congrArg (fun u : CMBasePoint k ⟶ B.obj => u.left (IsLocalRing.closedPoint k))
      (groupTranslation_apply B x y)
  obtain ⟨m,c,hc⟩ := fixed_labels_native44 g (fixedPoint48 B) K eq
    (fun x => (groupTranslation B x).hom.left) (fun x => (groupTranslation B x).hom.left.continuous)
    act (fun x hx => pres x ((hp x).mp ((eq x).mpr hx))) S (fun x hx => (mem x).mp hx)
  have inj : Function.Injective (j.app (CMBasePoint k)) := by
    intro x y e
    rw [isogenyMap_app, isogenyMap_app] at e
    exact ClosedField.ambient_injective (isogenyMap j) (CMBasePoint k) e
  have lower : B.dim ≤ D.dim := by
    refine actual_component_dimension_native42 (layers B) (layers D)
      (j.app (CMBasePoint k)) inj g fin fixed c ?_
    intro x y he
    rw [hs]
    exact hc x y he
  intro x
  by_contra hx
  have proper : K ≠ Set.univ := by
    intro h
    exact hx ((eq x).mp (by rw [h]; exact Set.mem_univ _))
  have upper := dim_lt_of_inducing (f := (isogenyMap j).left)
    (isogenyMap j).left.isClosedEmbedding.toIsEmbedding.isInducing hK proper
    (by rw [hr]; exact connectedComponentIn_subset _ _) B.dim_eq
  rw [D.dim_eq, B.dim_eq, Nat.cast_lt] at upper
  exact (Nat.not_lt.mpr lower) upper

#print axioms actual_closed_frame_native48
end Q473Plus.Lie.Grid.Model
