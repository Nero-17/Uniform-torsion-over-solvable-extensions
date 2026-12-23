import s06_17550_splitdual
import s06_17551_blockeval

namespace Q473.SplitTensorEval17551
open Polynomial MultTrace1755 SplitDual17550 SwapAction1755
open scoped Kronecker

variable {K B ι : Type*} [Field K] [CharZero K] [Fintype B] [DecidableEq B]
  [Fintype ι] (I M : B → Type*) [∀ b, Fintype (I b)] [∀ b, DecidableEq (I b)]
  [∀ b, Fintype (M b)] [∀ b, DecidableEq (M b)] [∀ b, Nonempty (M b)]
  (e d : ι → SplitDual17550.Block I K)

def S (b c : B) : BlockEval17551.Block I M K b c :=
  ∑ t, repeatAction (M b) (e t b) ⊗ₖ repeatAction (M c) (d t c)

#print axioms S

variable (dual : ∀ x, (∑ t, pairing I M (e t) x • d t) = x)
include dual

theorem entry (b c : B) (i j : I b) (u v : I c) (r s : M b) (p q : M c) :
    S I M e d b c ((i,r),(u,p)) ((j,s),(v,q)) =
      if r = s ∧ p = q then
        (if (⟨c,u,v⟩ : Pos I) = ⟨b,j,i⟩ then (Fintype.card (M b) : K)⁻¹ else 0)
      else 0 := by
  simp only [S, Matrix.sum_apply, Matrix.kronecker_apply, repeatAction, Matrix.of_apply]
  by_cases hr : r = s
  · by_cases hp : p = q
    · rw [if_pos (And.intro hr hp)]
      simp only [if_pos hr, if_pos hp, mul_one]
      exact splitdual I M e d dual b c i j u v
    · simp [hp]
  · simp [hr]

#print axioms entry

theorem off (b c : B) (h : b ≠ c) (x y : BlockEval17551.Idx I M b c) :
    S I M e d b c x y = 0 := by
  rcases x with ⟨⟨i,r⟩,u,p⟩
  rcases y with ⟨⟨j,s⟩,v,q⟩
  have hn : (⟨c,u,v⟩ : Pos I) ≠ ⟨b,j,i⟩ := fun he => h (congrArg Sigma.fst he.symm)
  rw [entry I M e d dual]
  simp only [if_neg hn, ite_self]

#print axioms off

theorem diag (b : B) (x y : BlockEval17551.Idx I M b b) :
    S I M e d b b x y =
      if swap x = y then (Fintype.card (M b) : K)⁻¹ else 0 := by
  rcases x with ⟨⟨i,r⟩,u,p⟩
  rcases y with ⟨⟨j,s⟩,v,q⟩
  rw [entry I M e d dual]
  change _ = if ((u,r),(i,p)) = ((j,s),(v,q)) then _ else _
  by_cases hr : r = s <;> by_cases hp : p = q <;>
    by_cases hu : u = j <;> by_cases hv : v = i <;>
    simp [hr, hp, hu, hv, Sigma.mk.inj_iff, show i = v ↔ v = i from eq_comm]

#print axioms diag

theorem annihilate (g : ℕ)
    (bounds : ∀ b, 2 ≤ Fintype.card (M b) ∧ Fintype.card (M b) ≤ 2*g) :
    aeval (S I M e d) (X * ∏ m ∈ Finset.Icc 2 (2*g), (((m : K[X]) * X)^2 - 1)) = 0 :=
  BlockEval17551.blockeval I M g bounds (S I M e d)
    (off I M e d dual) (diag I M e d dual)

#print axioms annihilate
end Q473.SplitTensorEval17551
