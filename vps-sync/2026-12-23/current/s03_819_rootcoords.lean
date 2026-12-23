import s03_819_basis
import s03_819_reduce
import s03_819_conditional

namespace Q473.RootCoords819
open QuadraticAlgebra

variable {p : ℕ} [Fact p.Prime] (D : ℤ_[p])

local notation "O₀" => QuadraticAlgebra ℤ_[p] D 0
local notation "K₀" => QuadraticAlgebra (ZMod p) (PadicInt.toZMod D) 0

theorem reduce_star (x : O₀) :
    Reduce819.reduce D (star x) = star (Reduce819.reduce D x) := by
  have hc := Basis819.conjugate_coordinates x
  have hr : (star x).re = x.re := congrArg Prod.fst hc
  have hi : (star x).im = -x.im := congrArg Prod.snd hc
  apply QuadraticAlgebra.ext
  · change PadicInt.toZMod (star x).re = _
    rw [hr]
    simp [Reduce819.reduce]
  · change PadicInt.toZMod (star x).im = _
    simp only [hi, map_neg]
    all_goals rfl

theorem root_coords (_hp : 5 ≤ p) (hD : ¬ IsSquare (PadicInt.toZMod D))
    (u : O₀ˣ) (hs : star (u : O₀) = ↑u⁻¹)
    (q : ℕ) (hq : 2 ≤ q)
    (ho : orderOf (Reduce819.reduce D (u : O₀)) = 2^q - 1) (h : ℕ) :
    IsUnit (((u : O₀) ^ (2^h : ℕ)).re) ∧ IsUnit (((u : O₀) ^ (2^h : ℕ)).im) := by
  letI : Fact (∀ r : ZMod p, r^2 ≠ PadicInt.toZMod D + 0 * r) :=
    ⟨fun r hr => hD ⟨r, by simpa [sq] using hr.symm⟩⟩
  let σ : K₀ ≃+* K₀ := starRingAut
  let red : ℤ_[p] →+* K₀ := (algebraMap (ZMod p) K₀).comp PadicInt.toZMod
  let v : K₀ := Reduce819.reduce D (u : O₀)
  let x : O₀ := (u : O₀) ^ (2^h : ℕ)
  have liftUnit (a : ℤ_[p]) (ha : red a ≠ 0) : IsUnit a := by
    apply (Reduce819.unit_iff a).mpr
    intro he
    apply ha
    change algebraMap (ZMod p) K₀ (PadicInt.toZMod a) = 0
    rw [he, map_zero]
  have fixRed (a : ℤ_[p]) : σ (red a) = red a := by
    change star (algebraMap (ZMod p) K₀ (PadicInt.toZMod a)) = _
    change star (algebraMap (ZMod p) K₀ (PadicInt.toZMod a)) = algebraMap (ZMod p) K₀ (PadicInt.toZMod a)
    apply QuadraticAlgebra.ext <;> simp
  have negOmega : σ omega = -omega := by
    change star (omega : K₀) = -omega
    apply QuadraticAlgebra.ext <;> simp
  have hinv : σ v * v = 1 := by
    change star (Reduce819.reduce D (u : O₀)) * Reduce819.reduce D (u : O₀) = 1
    rw [← reduce_star, hs, ← map_mul, Units.inv_mul, map_one]
  have hv : v ≠ 0 := by
    intro he
    rw [he, mul_zero] at hinv
    exact zero_ne_one hinv
  have hd : 1 < orderOf v := by
    rw [show orderOf v = 2^q - 1 from ho]
    have hl : (2:ℕ)^2 ≤ 2^q := Nat.pow_le_pow_right (by decide) hq
    omega
  have oddv : Odd (orderOf v) := by
    rw [show orderOf v = 2^q - 1 from ho]
    cases q with
    | zero => omega
    | succ k =>
      refine ⟨2^k - 1, ?_⟩
      rw [pow_succ]
      have hk : 0 < (2:ℕ)^k := by positivity
      omega
  have expansion : v ^ (2^h : ℕ) = red x.re + red x.im * omega := by
    change Reduce819.reduce D (u : O₀) ^ (2^h : ℕ) = _
    rw [← Reduce819.reduce_pow]
    change (⟨PadicInt.toZMod x.re, PadicInt.toZMod x.im⟩ : K₀) = _
    simp only [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def]
    all_goals rfl
  exact S819.coeff_units red liftUnit σ v omega x.re x.im h hv hd oddv
    (inv_eq_of_mul_eq_one_left hinv).symm negOmega (fixRed _) (fixRed _) expansion

end Q473.RootCoords819
