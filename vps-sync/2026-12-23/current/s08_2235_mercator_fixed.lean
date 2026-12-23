import s02_335_integral_series_action

namespace Q473.Mercator2235
open Matrix

variable (p : ℕ) [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mercator_fixed (g Y : Matrix ι ι ℤ_[p]) (v w : ι → ℤ_[p]) (k : ℕ)
    (hg : g - 1 = (p : ℤ_[p]) ^ 2 • Y)
    (hv : (g - 1) *ᵥ v = (p : ℤ_[p]) ^ k • w) :
    ∃ L C : Matrix ι ι ℤ_[p],
      HasSum (fun n : ℕ => ((-1 : ℚ_[p]) ^ n / ((n+1 : ℕ) : ℚ_[p])) •
        ((g - 1).map (algebraMap ℤ_[p] ℚ_[p])) ^ (n+1))
        (L.map (algebraMap ℤ_[p] ℚ_[p])) ∧
      L = C * (g - 1) ∧
      ∀ X : Matrix ι ι ℤ_[p],
        HasSum (fun n : ℕ => ((-1 : ℚ_[p]) ^ n / ((n+1 : ℕ) : ℚ_[p])) •
          ((g - 1).map (algebraMap ℤ_[p] ℚ_[p])) ^ (n+1))
          (X.map (algebraMap ℤ_[p] ℚ_[p])) →
        X = L ∧ ∀ j, (p : ℤ_[p]) ^ k ∣ (X *ᵥ v) j := by
  have ht : gᵀ - 1 = (g - 1)ᵀ := by rw [transpose_sub, transpose_one]
  obtain ⟨B, u, sums, factors, _⟩ :=
    Q473.IntegralSeries335.integral_series_action p
      (fun _ : Unit => gᵀ) (fun _ => Yᵀ) (fun _ => by rw [ht, hg, transpose_smul])
  let L := (B ())ᵀ
  let C := (u () : Matrix ι ι ℤ_[p])ᵀ
  have fac : L = C * (g - 1) := by
    dsimp only [L, C]
    rw [factors (), ht, transpose_mul, transpose_transpose]
  let T : Matrix ι ι ℚ_[p] →+ Matrix ι ι ℚ_[p] :=
    { toFun := fun A => Aᵀ
      map_zero' := transpose_zero
      map_add' := fun A D => transpose_add A D }
  have ct : Continuous T := by
    apply continuous_matrix
    intro i j
    exact (continuous_id : Continuous (id : Matrix ι ι ℚ_[p] → _)).matrix_elem j i
  let F := algebraMap ℤ_[p] ℚ_[p]
  have flip : ((gᵀ - 1).map F)ᵀ = (g - 1).map F := by
    rw [ht]
    rfl
  have tp (A : Matrix ι ι ℚ_[p]) (n : ℕ) : (A ^ n)ᵀ = Aᵀ ^ n := by
    induction n with
    | zero => rw [pow_zero, pow_zero, transpose_one]
    | succ n ih => rw [pow_succ, transpose_mul, ih, ← pow_succ']
  have hs : HasSum (fun n : ℕ => ((-1 : ℚ_[p]) ^ n / ((n+1 : ℕ) : ℚ_[p])) •
      ((g - 1).map F) ^ (n+1)) (L.map F) := by
    have h := (sums ()).map T ct
    change HasSum (fun n : ℕ => (((-1 : ℚ_[p]) ^ n / ((n+1 : ℕ) : ℚ_[p])) •
      ((gᵀ - 1).map F) ^ (n+1))ᵀ) (L.map F) at h
    simpa only [transpose_smul, tp, flip] using h
  refine ⟨L, C, hs, fac, ?_⟩
  intro X hx
  have eq : X = L := by
    ext i j
    exact congrArg (fun A : Matrix ι ι ℚ_[p] => A i j) (hx.unique hs)
  refine ⟨eq, fun j => ?_⟩
  rw [eq, fac, ← mulVec_mulVec, hv, mulVec_smul]
  exact ⟨(C *ᵥ w) j, rfl⟩

end Q473.Mercator2235
#print axioms Q473.Mercator2235.mercator_fixed
