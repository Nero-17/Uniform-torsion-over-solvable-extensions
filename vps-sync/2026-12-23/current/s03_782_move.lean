import Mathlib

namespace Q473.CE74.Move782

abbrev V (K : Type*) := K × K × K × K
variable {K : Type*} [Field K]

def B (v x : V K) : K :=
  v.1 * x.2.2.1 + v.2.1 * x.2.2.2 - v.2.2.1 * x.1 - v.2.2.2 * x.2.1

def T (v : V K) (a : K) (x : V K) : V K :=
  x + (a * B v x) • v

theorem right_add (v x y : V K) (c : K) :
    B v (x + c • y) = B v x + c * B v y := by
  simp [B] <;> ring

theorem left_add (v x y : V K) (c : K) :
    B (x + c • y) v = B x v + c * B y v := by
  simp [B] <;> ring

theorem self (v : V K) : B v v = 0 := by
  unfold B
  ring

theorem undo (v : V K) (a : K) (x : V K) : T v (-a) (T v a x) = x := by
  unfold T
  rw [right_add, self, mul_zero, add_zero, neg_mul, neg_smul, add_neg_cancel_right]

def transvection (v : V K) (a : K) : Equiv.Perm (V K) where
  toFun := T v a
  invFun := T v (-a)
  left_inv := undo v a
  right_inv := by
    intro x
    simpa only [neg_neg] using undo v (-a) x

theorem preserves (v : V K) (a : K) (x y : V K) :
    B (transvection v a x) (transvection v a y) = B x y := by
  change B (T v a x) (T v a y) = _
  have skew : B x v = -B v x := by unfold B; ring
  unfold T
  rw [left_add, right_add, right_add, self, skew]
  ring

theorem step (x y : V K) (h : B y x ≠ 0) :
    transvection (y - x) (B y x)⁻¹ x = y := by
  have hd : B (y - x) x = B y x := by
    simp [B] <;> ring
  change x + ((B y x)⁻¹ * B (y - x) x) • (y - x) = y
  rw [hd, inv_mul_cancel₀ h, one_smul, add_comm, sub_add_cancel]

def e₁ : V K := (1, 0, 0, 0)

theorem middle (v : V K) (hv : v ≠ 0) :
    ∃ w : V K, B w e₁ ≠ 0 ∧ B v w ≠ 0 := by
  rcases v with ⟨p,q,r,s⟩
  by_cases hp : p = 0
  · subst p
    by_cases hq : q = 0
    · subst q
      by_cases hr : r = 0
      · subst r
        have hs : s ≠ 0 := by
          intro h
          subst s
          exact hv rfl
        exact ⟨(0,1,1,0), by simp [B,e₁], by simp [B,hs]⟩
      · exact ⟨(1,0,1,0), by simp [B,e₁], by simp [B,hr]⟩
    · exact ⟨(0,0,1,1), by simp [B,e₁], by simp [B,hq]⟩
  · exact ⟨(0,0,1,0), by simp [B,e₁], by simp [B,hp]⟩

theorem move (v : V K) (hv : v ≠ 0) :
    ∃ (u w : V K) (a b : K), transvection w b (transvection u a e₁) = v := by
  obtain ⟨z,hz,hv'⟩ := middle v hv
  refine ⟨z - e₁, v - z, (B z e₁)⁻¹, (B v z)⁻¹, ?_⟩
  rw [step e₁ z hz, step z v hv']

end Q473.CE74.Move782
