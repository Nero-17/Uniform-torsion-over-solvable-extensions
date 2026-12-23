import Mathlib

namespace Q473.S08_2138

-- D is the scalar-extended derived series. For p = 2 take a = 1.
theorem conditional {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (D : ℕ → Submodule R M) (br : M →ₗ[R] M →ₗ[R] M)
    (closed : ∀ i x y, x ∈ D i → y ∈ D i → br x y ∈ D (i+1))
    (p a : R) (ha : a * 2 = p)
    (E F H : M) (he : br H E = (2 : R) • E)
    (hf : br F H = (2 : R) • F) (hh : br E F = H)
    (s c t : ℕ) (hs : s ≤ c * (t+1))
    (e0 : p^s • E ∈ D 0) (f0 : p^s • F ∈ D 0) (h0 : p^s • H ∈ D 0)
    (small : M → Prop) (w : small E ∨ small F ∨ small H)
    (bound : ℕ → ℕ → Prop)
    (descend : ∀ i j x, p^j • x ∈ D i → small x → bound i (j+s))
    (mono : ∀ i m n, m ≤ n → bound i m → bound i n) (h : ℕ) :
    (∃ j : ℕ, j ≤ 2^h * (s+1) - 1 ∧ p^j • E ∈ D h ∧
      p^j • F ∈ D h ∧ p^j • H ∈ D h ∧ bound h (j+s)) ∧
    bound h ((2*c+1) * 2^h * (t+1)) := by
  have gen : ∀ i : ℕ, ∃ j : ℕ, j+1 = 2^i * (s+1) ∧
      p^j • E ∈ D i ∧ p^j • F ∈ D i ∧ p^j • H ∈ D i := by
    intro i
    induction i with
    | zero => exact ⟨s, by simp, e0, f0, h0⟩
    | succ i ih =>
      obtain ⟨j, hj, ej, fj, hj'⟩ := ih
      have step (x y z : M) (b d : R) (bd : b*d = p)
          (rel : br x y = d • z) (hx : p^j • x ∈ D i) (hy : p^j • y ∈ D i) :
          p^(2*j+1) • z ∈ D (i+1) := by
        have u := (D (i+1)).smul_mem b (closed i _ _ hx hy)
        simp only [map_smul, LinearMap.smul_apply, rel, smul_smul] at u
        rw [show p^(2*j+1) = b * (p^j * (p^j * d)) by
              rw [pow_succ, two_mul, pow_add]
              calc
                _ = p^j * p^j * (b*d) := by rw [bd]
                _ = _ := by ring]
        exact u
      refine ⟨2*j+1, ?_, step H E E a 2 ha he hj' ej,
        step F H F a 2 ha hf fj hj', step E F H p 1 (mul_one p) (by simpa using hh) ej fj⟩
      rw [pow_succ, mul_comm (2^i), mul_assoc, ← hj]
      omega
  obtain ⟨j, hj, ej, fj, hj'⟩ := gen h
  have v : bound h (j+s) := by
    rcases w with we | wf | wh
    · exact descend h j E ej we
    · exact descend h j F fj wf
    · exact descend h j H hj' wh
  refine ⟨⟨j, by omega, ej, fj, hj', v⟩, mono h _ _ ?_ v⟩
  have hp : 1 ≤ (2:ℕ)^h := by exact Nat.succ_le_of_lt (by positivity)
  have h₁ := Nat.mul_le_mul_left (2^h) hs
  have h₂ := Nat.mul_le_mul_right s hp
  have h₃ : 0 ≤ 2^h * t := Nat.zero_le _
  nlinarith

end Q473.S08_2138
