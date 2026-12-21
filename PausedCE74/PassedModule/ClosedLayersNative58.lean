import Q473.Variety.ClosedBase
import Q473.PrimeBridge.TorusLevels
import Q473.Main.SolvableExtensions
import Q473.DepthBridge.LayerPoints

noncomputable section
namespace Q473Plus.Lie.Grid.Model
open Q473.Main Q473.Variety Q473.PrimeBridge Q473.DepthBridge

def closedKilled58 {Y X : Type} [AddCommGroup Y] [AddCommGroup X]
    (e : Y ≃+ X) (n : ℕ) : killedBy Y 3 n ≃+ killedBy X 3 n where
  toFun y := ⟨e y.val, by
    change (3^n : ℕ) • e y.val = 0
    have hy : (3^n : ℕ) • y.val = 0 := y.property
    rw [← map_nsmul, hy, map_zero]⟩
  invFun x := ⟨e.symm x.val, by
    change (3^n : ℕ) • e.symm x.val = 0
    have hx : (3^n : ℕ) • x.val = 0 := x.property
    rw [← map_nsmul, hx, map_zero]⟩
  left_inv y := Subtype.ext (e.symm_apply_apply y.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' y z := Subtype.ext (map_add e y.val z.val)

def closedCoordinates58 {k : Type} [Field k] [IsAlgClosed k] (D : AbelianVariety k)
    (E : LayerCoordinates 3 (Fin (2*D.dim)) D.Points) :
    LayerCoordinates 3 (Fin (2*D.dim)) (D.sections (CMBasePoint k)) where
  coord n hn := (closedKilled58 D.closedBaseEquiv n).trans (E.coord n hn)
  compatible := by
    intro m n hm hmn x y hxy a
    refine E.compatible m n hm hmn
      (closedKilled58 D.closedBaseEquiv n x)
      (closedKilled58 D.closedBaseEquiv m y) ?_ a
    change (3^(n-m) : ℕ) • D.closedBaseEquiv x.val = D.closedBaseEquiv y.val
    rw [← map_nsmul, hxy]

theorem closed_layer_point58 {k : Type} [Field k] [IsAlgClosed k] (D : AbelianVariety k)
    (E : LayerCoordinates 3 (Fin (2*D.dim)) D.Points) (n : ℕ) (hn : 0 < n)
    (v : Fin (2*D.dim) → ZMod (3^n)) :
    D.closedBaseEquiv (layerPoint (closedCoordinates58 D E) n v) = layerPoint E n v := by
  rw [layerPoint_pos _ _ hn, layerPoint_pos _ _ hn]
  exact D.closedBaseEquiv.apply_symm_apply _

theorem closed_layers58 (comparison : ComplexComparisonAll)
    (K : Type) [Field K] [NumberField K] :
    Nonempty (∀ D : AbelianVariety (AlgebraicClosure K),
      LayerCoordinates 3 (Fin (2*D.dim)) (D.sections (CMBasePoint (AlgebraicClosure K)))) := by
  have each (D : AbelianVariety (AlgebraicClosure K)) :
      Nonempty (LayerCoordinates 3 (Fin (2*D.dim)) (D.sections (CMBasePoint (AlgebraicClosure K)))) := by
    obtain ⟨ι,e,_⟩ := (comparison K).2 D
    exact ⟨closedCoordinates58 D (torusLevels D ι e 3)⟩
  exact ⟨fun D => Classical.choice (each D)⟩

#print axioms closed_layers58
end Q473Plus.Lie.Grid.Model
