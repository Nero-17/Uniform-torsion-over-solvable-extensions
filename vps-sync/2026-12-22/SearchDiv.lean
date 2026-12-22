import SearchPseudo

namespace Q473Plus.Effect.FiniteProof
open Polynomial
variable {K : Type*} [Field K] {p q : Polynomial K}

theorem pseudoStep_dvd_iff (hq : q ≠ 0) :
    q ∣ pseudoStep p q ↔ q ∣ p := by
  have sub : q ∣ (C p.leadingCoeff * X ^ (p.natDegree - q.natDegree)) * q :=
    dvd_mul_left _ _
  constructor
  · intro h
    have hv := dvd_add h sub
    unfold pseudoStep at hv
    rw [sub_add_cancel] at hv
    have hn : q.leadingCoeff ≠ 0 := fun e => hq (leadingCoeff_eq_zero.mp e)
    have h' := dvd_mul_of_dvd_right hv (C q.leadingCoeff⁻¹)
    rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hn,map_one,one_mul] at h'
  · intro h
    exact dvd_sub (dvd_mul_of_dvd_right h _) sub

theorem nonzero_lt_not_dvd (hp : p ≠ 0) (lt : p.natDegree < q.natDegree) :
    ¬ q ∣ p := by
  rintro ⟨r,eq⟩
  have hq : q ≠ 0 := fun e => hp (by rw [eq,e,zero_mul])
  have hr : r ≠ 0 := fun e => hp (by rw [eq,e,mul_zero])
  rw [eq,natDegree_mul hq hr] at lt
  omega

noncomputable def pseudoRemainder (q : Polynomial K) : ℕ → Polynomial K → Polynomial K
  | 0, p => p
  | n+1, p => if q.natDegree ≤ p.natDegree then
      pseudoRemainder q n (pseudoStep p q) else p

theorem pseudoRemainder_zero (q : Polynomial K) (fuel : ℕ) :
    pseudoRemainder q fuel 0 = 0 := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    rw [pseudoRemainder]
    split
    · simpa [pseudoStep] using ih
    · rfl

theorem pseudoRemainder_iff (fuel : ℕ) (hq : q ≠ 0)
    (enough : p.natDegree + 1 - q.natDegree ≤ fuel) :
    pseudoRemainder q fuel p = 0 ↔ q ∣ p := by
  induction fuel generalizing p with
  | zero =>
    by_cases hp : p = 0
    · subst p
      simp [pseudoRemainder_zero]
    · exact iff_of_false hp (nonzero_lt_not_dvd hp (by omega))
  | succ n ih =>
    by_cases hp : p = 0
    · subst p
      simp [pseudoRemainder_zero]
    rw [pseudoRemainder]
    split
    · rename_i le
      rw [← pseudoStep_dvd_iff (p := p) hq]
      rcases pseudoStep_drop hp hq le with hz | lt
      · rw [hz]
        simp [pseudoRemainder_zero]
      · exact ih (by omega)
    · exact iff_of_false hp (nonzero_lt_not_dvd hp (by omega))

theorem pseudoRemainder_test (fuel : ℕ) (hq : q ≠ 0)
    (enough : p.natDegree ≤ fuel) :
    pseudoRemainder q (fuel + 1) p = 0 ↔ q ∣ p :=
  pseudoRemainder_iff _ hq (by omega)

#print axioms pseudoStep_dvd_iff
#print axioms nonzero_lt_not_dvd
#print axioms pseudoRemainder_iff
#print axioms pseudoRemainder_test
end Q473Plus.Effect.FiniteProof
