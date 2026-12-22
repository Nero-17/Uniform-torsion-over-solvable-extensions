import SearchPseudo

namespace Q473Plus.Effect.FiniteProof
open Polynomial

variable {Ω : Type*} [Field Ω]

noncomputable def rawGcd : ℕ → Polynomial Ω → Polynomial Ω → Polynomial Ω
  | 0, p, _ => p
  | n+1, p, q => by
    classical
    exact if p = 0 then q else if q = 0 then p else
      if q.natDegree ≤ p.natDegree then rawGcd n (pseudoStep p q) q
      else rawGcd n p (pseudoStep q p)

theorem rawGcd_zero_left {n : ℕ} (hn : 0 < n) (q : Polynomial Ω) :
    rawGcd n 0 q = q := by
  cases n with
  | zero => omega
  | succ n => simp [rawGcd]

theorem rawGcd_zero_right {n : ℕ} (hn : 0 < n) (p : Polynomial Ω) :
    rawGcd n p 0 = p := by
  cases n with
  | zero => omega
  | succ n =>
    by_cases h : p = 0 <;> simp [rawGcd,h]

theorem rawGcd_eval₂ {E : Type*} [Field E] (f : Ω →+* E)
    (fuel : ℕ) (p q : Polynomial Ω) (h : p.natDegree + q.natDegree + 2 ≤ fuel) (y : E) :
    eval₂ f y (rawGcd fuel p q) = 0 ↔ eval₂ f y p = 0 ∧ eval₂ f y q = 0 := by
  classical
  induction fuel generalizing p q with
  | zero => omega
  | succ n ih =>
    have hn : 0 < n := by omega
    by_cases hp : p = 0
    · subst p
      rw [rawGcd_zero_left (Nat.succ_pos _)]
      simp
    by_cases hq : q = 0
    · subst q
      rw [rawGcd_zero_right (Nat.succ_pos _)]
      simp
    rw [rawGcd,if_neg hp,if_neg hq]
    by_cases hle : q.natDegree ≤ p.natDegree
    · rw [if_pos hle]
      refine Iff.trans ?_ (pseudoStep_common (p := p) f y hq)
      rcases pseudoStep_drop hp hq hle with hz | hd
      · rw [hz,rawGcd_zero_left hn]
        simp
      · exact ih _ _ (by omega)
    · rw [if_neg hle]
      refine Iff.trans ?_ (and_comm.trans
        ((pseudoStep_common (p := q) f y hp).trans and_comm))
      rcases pseudoStep_drop hq hp (le_of_not_ge hle) with hz | hd
      · rw [hz,rawGcd_zero_right hn]
        simp
      · exact ih _ _ (by omega)

theorem rawGcd_spec (fuel : ℕ) (p q : Polynomial Ω)
    (h : p.natDegree + q.natDegree + 2 ≤ fuel) (y : Ω) :
    (rawGcd fuel p q).eval y = 0 ↔ p.eval y = 0 ∧ q.eval y = 0 :=
  rawGcd_eval₂ (RingHom.id Ω) fuel p q h y

#print axioms rawGcd_spec
end Q473Plus.Effect.FiniteProof
