import Mathlib

namespace Q473Plus.Cad

variable {L V W : Type} [Field L] [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 3) V] [Module (ZMod 3) W]

def markedWeilTable2970 (pair : W → W → rootsOfUnity 3 L)
    (x : V ≃ₗ[ZMod 3] W) (a b : V) := pair (x a) (x b)

def markedWeilFibers2970 (pair : W → W → rootsOfUnity 3 L) :
    (V ≃ₗ[ZMod 3] W) ≃
      Σ t : Set.range (markedWeilTable2970 (V := V) pair),
        {x : V ≃ₗ[ZMod 3] W // markedWeilTable2970 pair x = t.val} where
  toFun x := ⟨⟨markedWeilTable2970 pair x, x, rfl⟩, x, rfl⟩
  invFun z := z.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨t, ht⟩, ⟨x, hx⟩⟩
    change markedWeilTable2970 pair x = t at hx
    subst t
    rfl

theorem markedWeilTables_finite2970 [_root_.Finite V]
    (pair : W → W → rootsOfUnity 3 L) :
    (Set.range (markedWeilTable2970 (V := V) pair)).Finite := by
  classical
  letI := Fintype.ofFinite V
  exact Set.toFinite _

theorem markedWeil_fiber_reframe2970 (pair : W → W → rootsOfUnity 3 L)
    (x : V ≃ₗ[ZMod 3] W) (g : V ≃ₗ[ZMod 3] V) :
    markedWeilTable2970 pair (g.trans x) = markedWeilTable2970 pair x ↔
      ∀ a b, markedWeilTable2970 pair x (g a) (g b) = markedWeilTable2970 pair x a b := by
  exact ⟨fun h a b => congrFun (congrFun h a) b, fun h => funext fun a => funext (h a)⟩

end Q473Plus.Cad
