import ExpDifferenceSum65
namespace Q473Plus.Lie
open NormedSpace
variable {p : ℕ} [Fact p.Prime] {A T : Type*} [Ring A] [Algebra ℤ_[p] A]
    [TopologicalSpace A] [CompactSpace A] [ContinuousSMul ℤ_[p] A]
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]

theorem exp_lattice66 (ι : A →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (n : ℕ) (x y u v : A)
    (hx : ∃ a : A, x = (p : ℤ_[p])^2 • a)
    (hy : ∃ b : A, y = (p : ℤ_[p])^2 • b)
    (h : ∃ z : A, x-y = (p : ℤ_[p])^n • z)
    (sx : HasSum (fun i : ℕ => (i.factorial : ℚ_[p])⁻¹ • (ι x)^i) (exp (ι x)))
    (sy : HasSum (fun i : ℕ => (i.factorial : ℚ_[p])⁻¹ • (ι y)^i) (exp (ι y)))
    (hu : ι u = exp (ι x)) (hv : ι v = exp (ι y)) :
    ∃ z : A, u - v = (p : ℤ_[p])^n • z := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  obtain ⟨z, hz⟩ := exp_difference_hasSum2233 ι cont n x y
    ⟨(p : ℤ_[p]) • a, by rw [ha, pow_two, mul_smul]⟩
    ⟨(p : ℤ_[p]) • b, by rw [hb, pow_two, mul_smul]⟩ h sx sy
  refine ⟨z, inj ?_⟩
  rw [map_sub, hu, hv]
  exact hz

theorem exp_lattice_action66 {n : ℕ} {u v : A}
    {M : Type*} [AddCommGroup M] [Module A M] [Module ℤ_[p] M]
    [IsScalarTower ℤ_[p] A M]
    (h : ∃ z : A, u - v = (p : ℤ_[p])^n • z) (w : M) :
    ∃ z : M, u • w - v • w = (p : ℤ_[p])^n • z := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z • w, by rw [← sub_smul, hz, smul_assoc]⟩

end Q473Plus.Lie
