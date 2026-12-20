import Mathlib

namespace Q473Plus.Effect.FiniteProof
open Polynomial
variable {Ω : Type} [Field Ω] [IsAlgClosed Ω]

theorem root_power_dvd (g P : Polynomial Ω) (hg : g ≠ 0)
    (cover : ∀ a : Ω, g.eval a = 0 → P.eval a = 0) :
    g ∣ P ^ g.natDegree := by
  by_cases h : g.natDegree = 0
  · have he : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero h
    have hc : g.coeff 0 ≠ 0 := by
      intro hz
      exact hg (he.trans (by rw [hz,map_zero]))
    exact (he.symm ▸ (isUnit_iff_ne_zero.mpr hc).map (C : Ω →+* Polynomial Ω) : IsUnit g).dvd
  have hd : g.degree ≠ 0 := by
    rw [degree_eq_natDegree hg]
    exact_mod_cast h
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root g hd
  obtain ⟨q,eq⟩ := dvd_iff_isRoot.mpr ha
  have hq : q ≠ 0 := by
    intro e
    exact hg (eq.trans (by rw [e,mul_zero]))
  have deg : g.natDegree = q.natDegree + 1 := by
    rw [eq,natDegree_mul (X_sub_C_ne_zero a) hq,natDegree_X_sub_C,add_comm]
  have sub : ∀ b : Ω, q.eval b = 0 → P.eval b = 0 := by
    intro b hb
    apply cover
    rw [eq,eval_mul,hb,mul_zero]
  have first : X - C a ∣ P := dvd_iff_isRoot.mpr (cover a ha)
  have rest := root_power_dvd q P hq sub
  rw [deg,pow_succ',eq]
  exact mul_dvd_mul first rest
termination_by g.natDegree
decreasing_by omega

theorem qualified_root_iff (g P : Polynomial Ω) (hg : g ≠ 0) :
    (∃ a : Ω, g.eval a = 0 ∧ P.eval a ≠ 0) ↔ ¬ g ∣ P ^ g.natDegree := by
  constructor
  · rintro ⟨a,ha,hp⟩ ⟨q,hq⟩
    have e := congrArg (fun f : Polynomial Ω => f.eval a) hq
    simp only [eval_pow,eval_mul,ha,zero_mul] at e
    exact pow_ne_zero _ hp e
  · intro h
    by_contra! bad
    exact h (root_power_dvd g P hg bad)

theorem all_zero_iff (E : List (Polynomial Ω)) (P : Polynomial Ω) (zero : ∀ g ∈ E, g = 0) :
    (∃ a : Ω, (∀ g ∈ E, g.eval a = 0) ∧ P.eval a ≠ 0) ↔ P ≠ 0 := by
  constructor
  · rintro ⟨a,_,h⟩ rfl
    exact h eval_zero
  · intro hp
    have ne : ∃ a : Ω, P.eval a ≠ 0 := by
      by_contra! h
      exact hp (Polynomial.funext fun a => (h a).trans eval_zero.symm)
    obtain ⟨a,ha⟩ := ne
    exact ⟨a,fun g hg => by rw [zero g hg,eval_zero],ha⟩

#print axioms root_power_dvd
#print axioms qualified_root_iff
#print axioms all_zero_iff
end Q473Plus.Effect.FiniteProof

