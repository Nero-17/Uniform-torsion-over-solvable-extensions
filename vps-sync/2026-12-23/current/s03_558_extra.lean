import Mathlib

namespace Q473.Extra558

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def coeff (p : ℕ) [Fact p.Prime] (a t : ℕ) (i k : Fin n) : Set ℤ_[p] :=
  {z | ∃ X : Matrix (Fin n) (Fin n) ℤ_[p], X.trace = 0 ∧
    (∀ u v : Fin n, ∃ d : ℕ, t + u.val ≤ n*d + v.val ∧ (p : ℤ_[p])^d ∣ X u v) ∧
    X i k = (p : ℤ_[p])^a * z}

theorem image (a s t : ℕ) (hn : 3 ≤ n) (_hs : 0 < s) (_hsn : s < n)
    (ht : t = a*n+s) (i k : Fin n) (hi : i.val = 0) (hk : k ≠ i) :
    PadicInt.toZMod '' coeff p a t i k =
      if s ≤ k.val then Set.univ else ({0} : Set (ZMod p)) := by
  have far (u v : Fin n) : t + u.val ≤ n * (t + u.val) + v.val := by
    have h := Nat.mul_le_mul_right (t + u.val) (show 1 ≤ n by omega)
    rw [one_mul] at h
    omega
  by_cases h : s ≤ k.val
  · rw [if_pos h]
    apply Set.eq_univ_of_forall
    intro b
    let z : ℤ_[p] := b.val
    refine ⟨z, ?_, (map_natCast PadicInt.toZMod b.val).trans (ZMod.natCast_zmod_val b)⟩
    let X : Matrix (Fin n) (Fin n) ℤ_[p] :=
      Matrix.of fun u v => if u = i ∧ v = k then (p : ℤ_[p])^a * z else 0
    refine ⟨X, ?_, ?_, by simp [X, dvd_mul_right]⟩
    · unfold Matrix.trace
      apply Finset.sum_eq_zero
      intro u _
      have hu : ¬ (u = i ∧ u = k) := fun e => hk (e.2.symm.trans e.1)
      simp [Matrix.diag_apply, X, hu]
    · intro u v
      by_cases huv : u = i ∧ v = k
      · obtain ⟨hu, hv⟩ := huv
        subst u
        subst v
        refine ⟨a, ?_, by simp [X, dvd_mul_right]⟩
        rw [ht, Nat.mul_comm a n]
        omega
      · exact ⟨t + u.val, far u v, by simp [X, huv]⟩
  · rw [if_neg h]
    apply Set.Subset.antisymm
    · rintro _ ⟨z, ⟨X, _, depth, hx⟩, rfl⟩
      obtain ⟨d, hd, hdvd⟩ := depth i k
      have had : a + 1 ≤ d := by
        by_contra! hda
        have hmul := Nat.mul_le_mul_left n (show d ≤ a by omega)
        rw [ht, Nat.mul_comm a n] at hd
        omega
      rw [hx] at hdvd
      obtain ⟨w, hw⟩ := dvd_trans (pow_dvd_pow (p : ℤ_[p]) had) hdvd
      rw [pow_succ, mul_assoc] at hw
      have hp : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      have hz := mul_left_cancel₀ (pow_ne_zero a hp) hw
      change PadicInt.toZMod z = 0
      rw [hz, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    · intro b hb
      obtain rfl : b = 0 := hb
      refine ⟨0, ⟨0, by simp, ?_, by simp⟩, map_zero _⟩
      intro u v
      exact ⟨t + u.val, far u v, by simp⟩

end Q473.Extra558
