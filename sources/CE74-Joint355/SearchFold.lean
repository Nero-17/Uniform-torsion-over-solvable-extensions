import SearchExpand
import SearchRoot

namespace Q473Plus.Effect.FiniteProof
open Atlas Polynomial

variable {R I F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

theorem basic_expand_iff (zero one : R) (c : R → F) (hzero : c zero = 0)
    (hone : c one = 1) (b : Basic R (Option I)) (x : I → Ω) (y : Ω) :
    b.holds c (fun i => Option.elim i y x) ↔
      (∀ p ∈ (b.equations.map (expand zero one)).map (coeffPoly c x), p.eval y = 0) ∧
        (coeffPoly c x (expand zero one b.invert)).eval y ≠ 0 := by
  simp only [Basic.holds, List.forall_mem_map, expand_spec zero one c hzero hone]

variable [IsAlgClosed Ω]

theorem fold_root_iff (g P : Polynomial Ω) :
    (∃ y : Ω, g.eval y = 0 ∧ P.eval y ≠ 0) ↔
      (g = 0 ∧ P ≠ 0) ∨ (g ≠ 0 ∧ ¬ g ∣ P ^ g.natDegree) := by
  by_cases hg : g = 0
  · subst g
    simpa using (all_zero_iff ([] : List (Polynomial Ω)) P (by simp))
  · simpa [hg] using qualified_root_iff g P hg

/-- Any polynomial representing the same common roots suffices, including zero
for an empty system. The invertibility condition uses the same specialization. -/
theorem basic_fold_iff (zero one : R) (c : R → F) (hzero : c zero = 0)
    (hone : c one = 1) (b : Basic R (Option I)) (x : I → Ω) (g : Polynomial Ω)
    (roots : ∀ y : Ω, g.eval y = 0 ↔
      ∀ p ∈ (b.equations.map (expand zero one)).map (coeffPoly c x), p.eval y = 0) :
    (∃ y : Ω, b.holds c (fun i => Option.elim i y x)) ↔
      (g = 0 ∧ coeffPoly c x (expand zero one b.invert) ≠ 0) ∨
      (g ≠ 0 ∧ ¬ g ∣ (coeffPoly c x (expand zero one b.invert)) ^ g.natDegree) := by
  rw [← fold_root_iff]
  exact exists_congr fun y =>
    (basic_expand_iff zero one c hzero hone b x y).trans (and_congr_left' (roots y).symm)

#print axioms basic_expand_iff
#print axioms fold_root_iff
#print axioms basic_fold_iff
end Q473Plus.Effect.FiniteProof
