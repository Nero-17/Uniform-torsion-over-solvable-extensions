import ReductionThree99
import Q473.DepthBridge.StablePoints

namespace Q473Plus.Lie.Grid.Model
open Q473.DepthBridge Q473.PrimeBridge Matrix

variable {G X : Type} [Group G] [AddCommGroup X] [DistribMulAction G X]
    {d : ℕ}

theorem actual_frame_three_native42 (E : LayerCoordinates 3 (Fin d) X)
    (g : G) (fin : IsOfFinOrder g)
    (fixed : ∀ v, g • layerPoint E 1 v = layerPoint E 1 v) :
    LayerCoordinates.representation G E g = 1 := by
  apply finite_reduction_three99 (LayerCoordinates.representation G E) g fin
  have same (v : Fin d → ZMod (3^1)) :
      ((LayerCoordinates.representation G E g).val.map
        (PadicInt.toZModPow (p := 3) 1)).mulVec v = v := by
    apply layerPoint_injective E 1
    exact (layerPoint_representation_action G E 1 (by decide) g v).trans (fixed v)
  apply Matrix.ext
  intro i j
  change ((LayerCoordinates.representation G E g).val.map
      (PadicInt.toZModPow (p := 3) 1)) i j = (1 : Matrix (Fin d) (Fin d) (ZMod (3^1))) i j
  have he := congrFun (same (Pi.single j 1)) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using he

theorem actual_frame_layers_native42 (E : LayerCoordinates 3 (Fin d) X)
    (g : G) (fin : IsOfFinOrder g)
    (fixed : ∀ v, g • layerPoint E 1 v = layerPoint E 1 v)
    (n : ℕ) (v : Fin d → ZMod (3^n)) :
    g • layerPoint E n v = layerPoint E n v := by
  by_cases hn : 0 < n
  · rw [← layerPoint_representation_action G E n hn g v,
        actual_frame_three_native42 E g fin fixed]
    change layerPoint E n (((PadicInt.toZModPow (p := 3) n).mapMatrix
      (1 : Matrix (Fin d) (Fin d) ℤ_[3])).mulVec v) = _
    rw [map_one, Matrix.one_mulVec]
  · have hz : n = 0 := Nat.eq_zero_of_not_pos hn
    subst n
    have h := layerPoint_killed E 0 v
    change (1 : ℕ) • layerPoint E 0 v = 0 at h
    rw [one_smul] at h
    rw [h, smul_zero]

#print axioms actual_frame_layers_native42
end Q473Plus.Lie.Grid.Model

