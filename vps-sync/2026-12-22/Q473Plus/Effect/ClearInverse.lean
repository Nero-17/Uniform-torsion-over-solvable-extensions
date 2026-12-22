import Q473Plus.Effect.ProjectivePresentation
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K : Type} [Field K] {n : ℕ}

theorem clear_inverse (f : MvPolynomial (Fin n) K)
    (I : Ideal (MvPolynomial (Fin (n+1)) K))
    (unit : rename Fin.succ f * X 0 - 1 ∈ I)
    (p : MvPolynomial (Fin (n+1)) K) :
    ∃ (m : ℕ) (q : MvPolynomial (Fin n) K),
      Ideal.Quotient.mk I (rename Fin.succ f) ^ m * Ideal.Quotient.mk I p =
        Ideal.Quotient.mk I (rename Fin.succ q) := by
  let v := Ideal.Quotient.mk I
  let a := v (rename Fin.succ f)
  have hu : a * v (X 0) = 1 := by
    have h : v (rename Fin.succ f * X 0 - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr unit
    rw [map_sub,map_one,map_mul,sub_eq_zero] at h
    exact h
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0,C c,by simp⟩
  | add p q hp hq =>
    obtain ⟨m,r,hr⟩ := hp
    obtain ⟨k,s,hs⟩ := hq
    refine ⟨m+k,f^k*r+f^m*s,?_⟩
    simp only [map_add,map_mul,map_pow,← hr,← hs,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨m,r,hr⟩ := hp
    refine Fin.cases ?_ (fun j => ?_) i
    · refine ⟨m+1,r,?_⟩
      rw [map_mul,pow_succ,← hr]
      change a^m * a * (v p * v (X 0)) = a^m * v p
      calc
        _ = a^m * v p * (a * v (X 0)) := by ring
        _ = _ := by rw [hu,mul_one]
    · refine ⟨m,r*X j,?_⟩
      rw [map_mul,← mul_assoc,hr,map_mul,rename_X,map_mul]
end Q473Plus.Effect.Payload
