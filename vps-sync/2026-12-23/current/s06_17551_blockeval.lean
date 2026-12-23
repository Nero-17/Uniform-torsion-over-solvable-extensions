import s06_17550_swapaction
import s06_17551_conditional

namespace Q473.BlockEval17551
open Polynomial SwapAction1755

variable {K B : Type*} [Field K] [CharZero K] [Fintype B]
  (I M : B → Type*) [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]
  [∀ b, Fintype (M b)] [∀ b, DecidableEq (M b)] [∀ b, Nonempty (M b)]

abbrev Idx (b c : B) := (I b × M b) × (I c × M c)
abbrev Block (K : Type*) (b c : B) := Matrix (Idx I M b c) (Idx I M b c) K

def projection (b c : B) : (∀ i j, Block I M K i j) →+* Block I M K b c where
  toFun f := f b c
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem blockeval (g : ℕ)
    (bounds : ∀ b, 2 ≤ Fintype.card (M b) ∧ Fintype.card (M b) ≤ 2*g)
    (S : ∀ b c, Block I M K b c)
    (off : ∀ b c, b ≠ c → ∀ x y, S b c x y = 0)
    (diag : ∀ b x y, S b b x y =
      if swap x = y then (Fintype.card (M b) : K)⁻¹ else 0) :
    aeval S (X * ∏ m ∈ Finset.Icc 2 (2*g), (((m : K[X]) * X)^2 - 1)) = 0 := by
  refine CE74.s06_17551_conditional (K := K) (D := Block I M K)
    (RingHom.id _) (fun _ _ h => h) (projection I M)
    (fun f hf => funext fun b => funext fun c => hf b c) g S ?_ ?_
  · intro b c h
    change S b c = 0
    exact Matrix.ext (off b c h)
  · intro b
    let P : Block I M K b b := Matrix.of fun x y => if swap x = y then 1 else 0
    refine ⟨Fintype.card (M b), (bounds b).1, (bounds b).2, P, ?_, ?_⟩
    · rw [sq]
      ext x y
      rw [Matrix.mul_apply, Fintype.sum_eq_single (swap x)]
      · have hs : swap (swap x) = x := rfl
        simp only [P, Matrix.of_apply, hs, if_true, one_mul, Matrix.one_apply]
      · intro z hz
        simp [P, Ne.symm hz]
    · change (Fintype.card (M b) : Block I M K b b) * S b b = P
      rw [← nsmul_eq_mul]
      ext x y
      rw [Matrix.smul_apply, nsmul_eq_mul, diag]
      have hn : (Fintype.card (M b) : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      by_cases h : swap x = y <;> simp [P, h, hn]

#print axioms blockeval
end Q473.BlockEval17551
