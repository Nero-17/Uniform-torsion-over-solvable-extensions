import s03_599_double
import s03_599_smith_matrix

namespace Q473.SignedSmith599
open Q473.CE74.Double599
variable {p : ℕ} [Fact p.Prime]

theorem signed_unit (k : ℚ_[p]) (hk : k ≠ 0) :
    ∃ (u : ℤ_[p]ˣ) (a b : ℕ), (a : ℤ) - b = k.valuation ∧
      k = (u.val : ℚ_[p]) * (p : ℚ_[p]) ^ a / (p : ℚ_[p]) ^ b := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let a := k.valuation.toNat
  let b := (-k.valuation).toNat
  have hab : (a : ℤ) - b = k.valuation := by unfold a b; omega
  let x := k * (p : ℚ_[p]) ^ (-k.valuation)
  have hx : x ≠ 0 := mul_ne_zero hk (zpow_ne_zero _ hp)
  have hn : ‖x‖ = 1 := by
    rw [Padic.norm_eq_zpow_neg_valuation hx]
    unfold x
    rw [Padic.valuation_mul hk (zpow_ne_zero _ hp), Padic.valuation_zpow,
      Padic.valuation_p]
    simp
  refine ⟨PadicInt.mkUnits hn, a, b, hab, ?_⟩
  rw [PadicInt.mkUnits_eq, mul_div_assoc, ← zpow_natCast, ← zpow_natCast,
      ← zpow_sub₀ hp, hab]
  unfold x
  rw [mul_assoc, ← zpow_add₀ hp, neg_add_cancel, zpow_zero, mul_one]

set_option maxHeartbeats 1200000 in
theorem signed_smith (B : Matrix (Fin 3) (Fin 3) ℚ_[p]) (hB : B.det ≠ 0)
    (N : ℕ) (A : Matrix (Fin 3) (Fin 3) ℤ_[p])
    (model : A.map (fun x => (x : ℚ_[p])) = (p : ℚ_[p]) ^ N • B)
    (U V : (Matrix (Fin 3) (Fin 3) ℤ_[p])ˣ)
    (e : Fin 3 → ℕ) (ord : Monotone e)
    (smith : U.val * A * V.val = Matrix.diagonal (fun i => (p : ℤ_[p]) ^ e i)) :
    let k := (-4 : ℚ_[p]) * B.det
    let D := k • B
    let X := col B 0
    let Y := col B 1
    let Z := col B 2
    bracket (bracket Z X) (bracket X Y) = col D 0 ∧
    bracket (bracket X Y) (bracket Y Z) = col D 1 ∧
    bracket (bracket Y Z) (bracket Z X) = col D 2 ∧
    ∃ (u : ℤ_[p]ˣ) (a b : ℕ) (C : Matrix (Fin 3) (Fin 3) ℤ_[p])
      (W : (Matrix (Fin 3) (Fin 3) ℤ_[p])ˣ),
      (a : ℤ) - b = k.valuation ∧
      k = (u.val : ℚ_[p]) * (p : ℚ_[p]) ^ a / (p : ℚ_[p]) ^ b ∧
      C = u.val • ((p : ℤ_[p]) ^ a • A) ∧
      C.map (fun x => (x : ℚ_[p])) = (p : ℚ_[p]) ^ (N+b) • D ∧
      W.val = (u⁻¹).val • U.val ∧
      W.val * C * V.val = Matrix.diagonal (fun i => (p : ℤ_[p]) ^ (e i + a)) ∧
      Monotone (fun i => e i + a) ∧
      ∀ i, ((e i + a : ℕ) : ℤ) - (N+b : ℕ) = ((e i : ℤ) - N) + k.valuation := by
  dsimp only
  let k := (-4 : ℚ_[p]) * B.det
  obtain ⟨hk,h0,h1,h2⟩ := cyclic_twice B hB
  have hc (j : Fin 3) : k • col B j = col (k • B) j := by
    ext i l
    fin_cases i <;> fin_cases l <;> simp [col, Matrix.smul_apply, smul_eq_mul]
  obtain ⟨u,a,b,hab,hu⟩ := signed_unit k hk
  let W : (Matrix (Fin 3) (Fin 3) ℤ_[p])ˣ :=
    ⟨(u⁻¹).val • U.val, u.val • (U⁻¹).val,
     by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul, Units.mul_inv],
     by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.mul_inv, one_smul, Units.inv_mul]⟩
  obtain ⟨hs,ho⟩ := Q473.Smith599.scale_same_units A U V e ord smith a
  refine ⟨h0.trans (hc 0), h1.trans (hc 1), h2.trans (hc 2), u,a,b,
    u.val • ((p : ℤ_[p]) ^ a • A), W, hab,hu,rfl,?_,rfl,?_,ho,?_⟩
  · have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have he := (eq_div_iff (pow_ne_zero b hp)).mp hu
    ext i j
    have hij := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℚ_[p] => M i j) model
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hij
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, PadicInt.coe_mul,
      PadicInt.coe_pow, PadicInt.coe_natCast, hij, pow_add]
    change (u.val : ℚ_[p]) * ((p : ℚ_[p]) ^ a * ((p : ℚ_[p]) ^ N * B i j)) =
      (p : ℚ_[p]) ^ N * (p : ℚ_[p]) ^ b * (k * B i j)
    rw [← mul_assoc, ← he]
    ring
  · change ((u⁻¹).val • U.val) * _ * _ = _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul]
    exact hs
  · intro i
    unfold k at hab
    omega

end Q473.SignedSmith599
