import DerivedInitial24

namespace Q473Plus.Lie.Grid.Model
open Filter Topology
variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[3]

theorem first_entry91 (A : M) (hne : A ≠ 1) (hcong : ∃ B : M, A = 1 + 3 * B) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ X : M, A = 1 + 3^n * X ∧ ∃ i j, ¬ (3:ℤ_[3]) ∣ X i j := by
  classical
  have scale (n : ℕ) (X : M) : (3:M)^n * X = (3:ℤ_[3])^n • X := by
    have e := nsmul_eq_mul (3^n : ℕ) X
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_smul_eq_nsmul] using
      (e.symm.trans (Nat.cast_smul_eq_nsmul ℤ_[3] (3^n : ℕ) X).symm)
  have stop : ∃ n : ℕ, ¬ ∃ X : M, A = 1 + 3^(n+1) * X := by
    by_contra! all
    choose X hX using all
    have lim := integral_error24 (p := 3) X (fun n => n+1) (tendsto_add_atTop_nat 1)
    have eq : (fun n => ((3:ℕ) : ℤ_[3])^(n+1) • X n) = fun _ : ℕ => A - 1 := by
      funext n
      rw [Nat.cast_ofNat, ← scale, hX n, add_sub_cancel_left]
    rw [eq] at lim
    exact hne (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds lim))
  let n := Nat.find stop
  have bad : ¬ ∃ X : M, A = 1 + 3^(n+1) * X := Nat.find_spec stop
  have pos : 1 ≤ n := by
    by_contra! hn
    rw [show n = 0 by omega, zero_add, pow_one] at bad
    exact bad hcong
  have prev : ∃ X : M, A = 1 + 3^n * X := by
    have good := not_not.mp (Nat.find_min stop (show n-1 < Nat.find stop from
      (show n-1 < n by omega)))
    rw [Nat.sub_add_cancel pos] at good
    exact good
  obtain ⟨X,hX⟩ := prev
  refine ⟨n,pos,X,hX,?_⟩
  by_contra! hall
  choose Y hY using hall
  have e : X = 3 * (Matrix.of Y : M) := by
    rw [← pow_one (3:M), scale, pow_one]
    apply Matrix.ext
    intro i j
    change X i j = (3 : ℤ_[3]) * Y i j
    exact hY i j
  apply bad
  exact ⟨Matrix.of Y, by rw [hX,e,pow_succ,mul_assoc]⟩

theorem first_residue91 (X : M) (nonzero : ∃ i j, ¬ (3:ℤ_[3]) ∣ X i j) :
    X.map (Ideal.Quotient.mk (Ideal.span {(3:ℤ_[3])})) ≠ 0 := by
  obtain ⟨i,j,hij⟩ := nonzero
  intro h
  apply hij
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact congrArg (fun Y => Y i j) h

end Q473Plus.Lie.Grid.Model
