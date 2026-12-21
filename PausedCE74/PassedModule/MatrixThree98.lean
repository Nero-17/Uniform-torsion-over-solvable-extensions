import FiniteOrder91
import FirstEntry91

namespace Q473Plus.Lie.Grid.Model

variable {d : ℕ}
local notation "M₃" => Matrix (Fin d) (Fin d) ℤ_[3]

theorem matrix_three_cancel98 (z : M₃) (hz : (3 : M₃) * z = 0) : z = 0 := by
  have he : (3 : M₃) = 1 + 1 + 1 := by norm_num
  rw [he, add_mul, add_mul, one_mul] at hz
  apply Matrix.ext
  intro i j
  have hij := congrArg (fun B : M₃ => B i j) hz
  change z i j + z i j + z i j = 0 at hij
  have h : (3 : ℤ_[3]) * z i j = 0 := by
    rw [show (3 : ℤ_[3]) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
    exact hij
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem finite_matrix_three98 {G : Type*} [Group G]
    (τ : G →* M₃ˣ) (g : G) (hg : IsOfFinOrder g)
    (hcong : ∃ B : M₃, (τ g).val = 1 + 3 * B) : τ g = 1 := by
  apply Units.ext
  change (τ g).val = 1
  by_contra hne
  obtain ⟨n, hn, X, hX, i, j, hij⟩ := first_entry91 (τ g).val hne hcong
  letI : Nonempty (Fin d) := ⟨i⟩
  let ρ : M₃ →+* Matrix (Fin d) (Fin d) (ZMod 3) :=
    (PadicInt.toZModPow (p := 3) 1).mapMatrix
  have hz := finite_order_layer91 ρ matrix_three_cancel98 τ g hg X n hn hX
  have hentry : PadicInt.toZModPow 1 (X i j) = 0 :=
    congrArg (fun A : Matrix (Fin d) (Fin d) (ZMod 3) => A i j) hz
  have hd : ((3 : ℕ) : ℤ_[3]) ^ 1 ∣ X i j := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    exact hentry
  exact hij (by simpa using hd)

end Q473Plus.Lie.Grid.Model
