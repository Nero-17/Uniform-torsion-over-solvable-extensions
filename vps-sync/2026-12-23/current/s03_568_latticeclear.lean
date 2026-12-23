import Mathlib

namespace Q473.LatticeClear568

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (B : LinearMap.BilinForm K V)

private theorem transvection_iterate (alt : B.IsAlt) (v x : V) (n : ℕ) :
    (fun y : V => y + B y v • v)^[n] x = x + ((n : K) * B x v) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rw [B.add_left, B.smul_left, alt.self_eq_zero, mul_zero, add_zero,
      Nat.cast_succ, add_mul, one_mul, add_smul, add_assoc]

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Finite ι]

theorem clearLattice (v : ι → ℚ_[p]) :
    ∃ d : ℤ_[p], d ≠ 0 ∧ ∃ w : ι → ℤ_[p],
      (fun i => algebraMap ℤ_[p] ℚ_[p] (w i)) =
        (algebraMap ℤ_[p] ℚ_[p] d) • v := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ_[p]) v
  refine ⟨d.val, nonZeroDivisors.ne_zero d.property, fun i => (hd i).choose, ?_⟩
  funext i
  exact (hd i).choose_spec.trans (Algebra.smul_def d.val (v i))

theorem commute_all (C : LinearMap.BilinForm ℚ_[p] (ι → ℚ_[p])) (alt : C.IsAlt)
    (F : Module.End ℚ_[p] (ι → ℚ_[p]))
    (comm : ∀ w : ι → ℤ_[p], ∃ m : ℕ, 0 < m ∧
      Function.Commute F ((fun x : ι → ℚ_[p] =>
        x + C x (fun i => algebraMap ℤ_[p] ℚ_[p] (w i)) •
          (fun i => algebraMap ℤ_[p] ℚ_[p] (w i)))^[m])) :
    ∀ v : ι → ℚ_[p], Function.Commute F (fun x => x + C x v • v) := by
  intro v x
  obtain ⟨d, hd, w, hw⟩ := clearLattice v
  obtain ⟨m, hm, h⟩ := comm w
  let c := algebraMap ℤ_[p] ℚ_[p] d
  have hc : c ≠ 0 := by
    intro hz
    exact hd (IsFractionRing.injective ℤ_[p] ℚ_[p] (hz.trans (map_zero _).symm))
  have hn : (m : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have e := h x
  rw [transvection_iterate C alt, transvection_iterate C alt, hw] at e
  have scale (y : ι → ℚ_[p]) :
      ((m : ℚ_[p]) * C y (c • v)) • (c • v) =
        ((m : ℚ_[p]) * c ^ 2) • (C y v • v) := by
    rw [C.smul_right, smul_smul, smul_smul]
    congr 1
    ring
  rw [scale, scale, map_add, map_smul] at e
  have hn' := mul_ne_zero hn (pow_ne_zero 2 hc)
  have he := congrArg (fun z : ι → ℚ_[p] => ((m : ℚ_[p]) * c ^ 2)⁻¹ • z)
    (add_left_cancel e)
  simp only [inv_smul_smul₀ hn'] at he
  change F (x + C x v • v) = F x + C (F x) v • v
  rw [map_add, he]

#print axioms clearLattice
#print axioms commute_all
end Q473.LatticeClear568
