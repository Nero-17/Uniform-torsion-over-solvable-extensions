import Stab

namespace Q473Plus.Cad
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

def rigidDivision473 (e : V ≃+ W) (N : ℕ) :
    ↥(division V N) ≃+ ↥(division W N) where
  toFun x := ⟨e x.val, by
    change N • e x.val = 0
    have hx : N • x.val = 0 := x.property
    rw [← map_nsmul, hx, map_zero]⟩
  invFun y := ⟨e.symm y.val, by
    change N • e.symm y.val = 0
    have hy : N • y.val = 0 := y.property
    rw [← map_nsmul, hy, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

theorem rigidTateCompat473 (e : V ≃+ W) (p n : ℕ)
    (x : ↥(division V (p ^ (n + 1)))) (y : ↥(division V (p ^ n)))
    (h : p • x.val = y.val) :
    p • (rigidDivision473 e (p ^ (n + 1)) x).val =
      (rigidDivision473 e (p ^ n) y).val := by
  change p • e x.val = e y.val
  rw [← map_nsmul, h]

end Q473Plus.Cad
