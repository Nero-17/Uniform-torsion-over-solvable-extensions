import ITatePrimary
import Stab

namespace Q473.ITateProd
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

variable {M : Type} [AddCommGroup M] {p : ℕ}

theorem primary_surj (h : Function.Surjective (fun x : M => p • x)) :
    Function.Surjective (fun x : primary p M => p • x) := by
  intro x
  obtain ⟨y, hy⟩ := h x.val
  change p • y = x.val at hy
  obtain ⟨n, hn⟩ := x.property
  have hm : y ∈ primary p M := by
    refine ⟨n + 1, ?_⟩
    rw [pow_succ, mul_smul, hy]
    exact hn
  exact ⟨⟨y, hm⟩, Subtype.ext hy⟩

def primaryDivisionEquiv (p n : ℕ) (M : Type) [AddCommGroup M] :
    ↥(division ↥(primary p M) (p ^ n)) ≃+ ↥(division M (p ^ n)) where
  toFun x := ⟨x.val.val, by
    have hx : p ^ n • x.val = 0 := x.property
    exact congrArg (fun z : primary p M => z.val) hx⟩
  invFun y := ⟨⟨y.val, ⟨n, y.property⟩⟩, by
    change p ^ n • (⟨y.val, ⟨n, y.property⟩⟩ : primary p M) = 0
    apply Subtype.ext
    exact y.property⟩
  left_inv x := rfl
  right_inv y := rfl
  map_add' x y := rfl

end Q473.ITateProd
