import ActualFrameLayersNative42
import TorsionDimensionNative06

namespace Q473Plus.Lie.Grid.Model
open Q473.DepthBridge Q473.PrimeBridge

variable {G X Y C : Type} [Group G] [AddCommGroup X] [DistribMulAction G X]
    [AddCommGroup Y] [Finite C] {a r : ℕ}

theorem actual_component_dimension_native42
    (E : LayerCoordinates 3 (Fin (2*a)) X)
    (F : LayerCoordinates 3 (Fin (2*r)) Y)
    (j : Y →+ X) (inj : Function.Injective j)
    (g : G) (fin : IsOfFinOrder g)
    (fixed : ∀ v, g • layerPoint E 1 v = layerPoint E 1 v)
    (component : {x : X // g • x = x} → C)
    (same : ∀ x y, component x = component y → x.val - y.val ∈ j.range) :
    a ≤ r := by
  classical
  letI := Fintype.ofFinite C
  let P (n : ℕ) (v : Fin (2*a) → ZMod (3^n)) : {x : X // g • x = x} :=
    ⟨layerPoint E n v, actual_frame_layers_native42 E g fin fixed n v⟩
  have card (t n : ℕ) :
      Fintype.card (Fin (2*t) → ZMod (3^n)) = 3^(2*t*n) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul, Nat.mul_comm n]
  refine torsion_dimension_native06 (g := a) (r := r)
    (fun n => Fin (2*a) → ZMod (3^n)) (card a) (fun n v => component (P n v)) ?_
  intro n c
  rw [← card r n]
  by_cases h : Nonempty {v : Fin (2*a) → ZMod (3^n) // component (P n v) = c}
  · obtain ⟨u⟩ := h
    have pre (v : {v : Fin (2*a) → ZMod (3^n) // component (P n v) = c}) :
        ∃ w, j (layerPoint F n w) = layerPoint E n v.val - layerPoint E n u.val := by
      obtain ⟨y,hy⟩ := same (P n v.val) (P n u.val) (v.property.trans u.property.symm)
      change j y = layerPoint E n v.val - layerPoint E n u.val at hy
      have killed : (3^n : ℕ) • y = 0 := by
        apply inj
        rw [map_nsmul, hy, smul_sub, layerPoint_killed, layerPoint_killed, sub_self, map_zero]
      obtain ⟨w,hw⟩ := layerPoint_onto F n y killed
      exact ⟨w, (congrArg j hw).trans hy⟩
    choose f hf using pre
    apply Fintype.card_le_of_injective f
    intro x y he
    apply Subtype.ext
    apply layerPoint_injective E n
    have eq := (hf x).symm.trans ((congrArg (fun w => j (layerPoint F n w)) he).trans (hf y))
    simpa only [sub_add_cancel] using congrArg (fun z => z + layerPoint E n u.val) eq
  · letI : IsEmpty {v : Fin (2*a) → ZMod (3^n) // component (P n v) = c} :=
      ⟨fun v => h ⟨v⟩⟩
    simp

#print axioms actual_component_dimension_native42
end Q473Plus.Lie.Grid.Model
