import SearchCoeffSplit
import SearchDiv
import SearchCancel

namespace Q473Plus.Effect.FiniteProof
open Atlas
variable {R I F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

def modTest (zero one : R) (v : List (Formula R I)) (b : Formula R I) :
    ℕ → List (Formula R I) → Test R I
  | 0, l => splitCoeffs l (.zero (.coeff one)) (fun _ _ => .zero (.coeff zero))
  | n+1, l => splitCoeffs l (.zero (.coeff one)) (fun u a =>
      if v.length ≤ u.length then modTest zero one v b n (cancelCoeffs zero u v a b)
      else .zero (.coeff zero))

theorem modTest_spec (zero one : R) (c : R → F) (hz : c zero = 0) (ho : c one = 1)
    (x : I → Ω) (v : List (Formula R I)) (b : Formula R I)
    (hb : MvPolynomial.aeval x (b.poly c) ≠ 0)
    (fuel : ℕ) (l : List (Formula R I)) :
    (modTest zero one v b fuel l).holds c x ↔
      pseudoRemainder (coeffPoly c x (v ++ [b])) fuel (coeffPoly c x l) ≠ 0 := by
  induction fuel generalizing l with
  | zero =>
    rw [modTest,pseudoRemainder]
    apply splitCoeffs_spec c x l _ _ (fun p => p ≠ 0)
    · simp [Test.holds,Formula.poly,ho]
    · intro u a ha
      have hn := (coeffPoly_degree c x u a ha).1
      simp [Test.holds,Formula.poly,hz,hn]
  | succ n ih =>
    rw [modTest]
    apply splitCoeffs_spec c x l _ _
      (fun p => pseudoRemainder (coeffPoly c x (v ++ [b])) (n+1) p ≠ 0)
    · rw [pseudoRemainder_zero]
      simp [Test.holds,Formula.poly,ho]
    · intro u a ha
      obtain ⟨hn,du,_⟩ := coeffPoly_degree c x u a ha
      obtain ⟨_,dv,_⟩ := coeffPoly_degree c x v b hb
      rw [pseudoRemainder,dv,du]
      by_cases le : v.length ≤ u.length
      · simp only [if_pos le,ih,cancelCoeffs_spec zero c hz x u v a b ha hb]
      · simp [le,Test.holds,Formula.poly,hz,hn]

#print axioms modTest_spec
end Q473Plus.Effect.FiniteProof
