import Q473Plus.Lie.ExpDifference
namespace Q473Plus.Lie
open NormedSpace Nat
variable {p : ℕ} [Fact p.Prime] {A T : Type*} [Ring A] [Algebra ℤ_[p] A]
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]

theorem strict_power_difference (n : ℕ) (x y : A) (hx : ∃ a : A, x = (p : ℤ_[p])^2 • a)
    (hy : ∃ b : A, y = (p : ℤ_[p])^2 • b) (h : ∃ z : A, x-y = (p : ℤ_[p])^n • z)
    (j : ℕ) : ∃ z : A, x^(j+2)-y^(j+2) = (p : ℤ_[p])^(n+1+(j+1)) • z := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨u,hu⟩ := power_difference (p : ℤ_[p]) n x y
    ⟨_,by rw [ha,sq,mul_smul]⟩ ⟨_,by rw [hb,sq,mul_smul]⟩ h j
  obtain ⟨z,hz⟩ := h
  refine ⟨u*a + (p : ℤ_[p])^j • (b^(j+1)*z),?_⟩
  calc
    _ = (x^(j+1)-y^(j+1))*x + y^(j+1)*(x-y) := by
      rw [pow_succ x (j+1),pow_succ y (j+1),sub_mul,mul_sub]
      abel
    _ = _ := by
      rw [hu,hz,ha,hb,smul_pow,smul_mul_assoc,mul_smul_comm,smul_smul,
        smul_mul_assoc,mul_smul_comm,smul_smul,smul_add,smul_smul,
        ← pow_mul,← pow_add,← pow_add,← pow_add,
        show n+j+2=n+1+(j+1) by omega,show 2*(j+1)+n=n+1+(j+1)+j by omega]

theorem strict_factorial_difference (n : ℕ) (x y : A) (hx : ∃ a : A, x = (p : ℤ_[p])^2 • a)
    (hy : ∃ b : A, y = (p : ℤ_[p])^2 • b) (h : ∃ z : A, x-y = (p : ℤ_[p])^n • z)
    (j : ℕ) : ∃ z : A, x^(j+2)-y^(j+2) = ((j+2).factorial : ℤ_[p]) • ((p : ℤ_[p])^(n+1) • z) := by
  obtain ⟨u,hu⟩ := Q473Plus.Exact.padicFactor (p := p) _ (factorial_pos (j+2))
  obtain ⟨z,hz⟩ := strict_power_difference n x y hx hy h j
  have lt := multiplicity_factorial_lt_of_ne_zero p (Nat.succ_ne_zero (j+1))
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ lt)
  refine ⟨(↑(u⁻¹) : ℤ_[p]) • ((p : ℤ_[p])^m • z),?_⟩
  rw [hz,hu]
  simp only [smul_smul]
  congr 1
  nth_rw 1 [hm]
  rw [pow_add (p : ℤ_[p]) (n+1),pow_add (p : ℤ_[p]) (multiplicity p (j+2).factorial)]
  calc
    _ = (p : ℤ_[p]) ^ multiplicity p (j+2).factorial *
        (p : ℤ_[p]) ^ (n+1) * (p : ℤ_[p]) ^ m * ((u : ℤ_[p]) * (↑(u⁻¹) : ℤ_[p])) := by
      rw [Units.mul_inv,mul_one]
      ring
    _ = _ := by ring

variable [TopologicalSpace A] [CompactSpace A] [ContinuousSMul ℤ_[p] A]
theorem strict_exp_difference (ι : A →+* T) (cont : Continuous ι)
    (n : ℕ) (x y : A) (hx : ∃ a : A, x = (p : ℤ_[p])^2 • a)
    (hy : ∃ b : A, y = (p : ℤ_[p])^2 • b) (h : ∃ z : A, x-y = (p : ℤ_[p])^n • z)
    (sx : ι x ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    (sy : ι y ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius) :
    ∃ z : A, exp (ι x) - exp (ι y) - ι (x-y) = ι ((p : ℤ_[p])^(n+1) • z) := by
  let F : A →+ T :=
    { toFun := fun a => ι ((p : ℤ_[p])^(n+1) • a)
      map_zero' := by simp
      map_add' := by intros; rw [smul_add,map_add] }
  have cf : Continuous F := cont.comp (continuous_const.smul continuous_id)
  have cl : IsClosed (F.range : Set T) := (isCompact_range cf).isClosed
  have eq : exp (ι x) - exp (ι y) - ι (x-y) ∈ F.range := by
    apply Q473Plus.Exact.closedSeriesError F.range cl
      ((expSeries_hasSum_exp_of_mem_ball' (ι x) sx).sub (expSeries_hasSum_exp_of_mem_ball' (ι y) sy))
      (hasSum_ite_eq (1 : ℕ) (ι (x-y)))
    intro i
    change ((i.factorial : ℚ_[p])⁻¹ • (ι x)^i -
      (i.factorial : ℚ_[p])⁻¹ • (ι y)^i) - (if i = 1 then ι (x-y) else 0) ∈ F.range
    match i with
    | 0 => simp
    | 1 => simp
    | j+2 =>
      obtain ⟨z,hz⟩ := strict_factorial_difference n x y hx hy h j
      rw [ite_eq_right (by omega),sub_zero]
      refine ⟨z,?_⟩
      change ι ((p : ℤ_[p])^(n+1) • z) = _
      rw [← smul_sub,← map_pow,← map_pow,← map_sub,hz,Nat.cast_smul_eq_nsmul,
        map_nsmul,← Nat.cast_smul_eq_nsmul ℚ_[p],inv_smul_smul₀]
      exact_mod_cast Nat.factorial_ne_zero (j+2)
  obtain ⟨z,hz⟩ := eq
  exact ⟨z,hz.symm⟩
end Q473Plus.Lie
