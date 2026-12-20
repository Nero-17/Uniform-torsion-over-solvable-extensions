import SearchCoeffSplit
import SearchCancel
import SearchGcd
namespace Q473Plus.Effect.FiniteProof
open Atlas
variable {R I F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

def gcdTest (zero : R) : ℕ → List (Formula R I) → List (Formula R I) →
    (List (Formula R I) → Test R I) → Test R I
  | 0,p,_,k => k p
  | n+1,p,q,k =>
    splitCoeffs p (k q) fun u a =>
      splitCoeffs q (k p) fun v b =>
        if v.length ≤ u.length then gcdTest zero n (cancelCoeffs zero u v a b) q k
        else gcdTest zero n p (cancelCoeffs zero v u b a) k

set_option maxHeartbeats 1500000 in
theorem gcdTest_spec (zero : R) (c : R → F) (hz : c zero = 0) (x : I → Ω)
    (n : ℕ) (p q : List (Formula R I)) :
    ∃ l, coeffPoly c x l = rawGcd n (coeffPoly c x p) (coeffPoly c x q) ∧
      ∀ k, (gcdTest zero n p q k).holds c x ↔ (k l).holds c x := by
  classical
  induction n generalizing p q with
  | zero => exact ⟨p,rfl,fun _ => Iff.rfl⟩
  | succ n ih =>
    obtain ⟨p',ep,_,hp,kp⟩ := trimCoeffs_spec c x p
    obtain ⟨q',eq,_,hq,kq⟩ := trimCoeffs_spec c x q
    rw [rawGcd]
    rcases hp with rfl | ⟨u,a,rfl,ha⟩
    · have e : coeffPoly c x p = 0 := ep
      rw [if_pos e]
      exact ⟨q,rfl,fun k => by rw [gcdTest,splitCoeffs,kp]; rfl⟩
    obtain ⟨np,dp,_⟩ := coeffPoly_degree c x u a ha
    rw [if_neg (ep.symm ▸ np : coeffPoly c x p ≠ 0)]
    rcases hq with rfl | ⟨v,b,rfl,hb⟩
    · have e : coeffPoly c x q = 0 := eq
      rw [if_pos e]
      refine ⟨p,rfl,fun k => ?_⟩
      simp only [gcdTest,splitCoeffs,kp,kq,List.reverse_append,List.reverse_singleton,
        List.singleton_append,List.reverse_reverse,List.reverse_nil]
    obtain ⟨nq,dq,_⟩ := coeffPoly_degree c x v b hb
    rw [if_neg (eq.symm ▸ nq : coeffPoly c x q ≠ 0),ep,eq,dp,dq]
    by_cases h : v.length ≤ u.length
    · obtain ⟨l,el,kl⟩ := ih (cancelCoeffs zero u v a b) q
      rw [cancelCoeffs_spec zero c hz x u v a b ha hb,eq] at el
      rw [if_pos h]
      refine ⟨l,el,fun k => ?_⟩
      simp only [gcdTest,splitCoeffs,kp,kq,List.reverse_append,List.reverse_singleton,
        List.singleton_append,List.reverse_reverse,if_pos h,kl]
    · obtain ⟨l,el,kl⟩ := ih p (cancelCoeffs zero v u b a)
      rw [cancelCoeffs_spec zero c hz x v u b a hb ha,ep] at el
      rw [if_neg h]
      refine ⟨l,el,fun k => ?_⟩
      simp only [gcdTest,splitCoeffs,kp,kq,List.reverse_append,List.reverse_singleton,
        List.singleton_append,List.reverse_reverse,if_neg h,kl]
#print axioms gcdTest_spec
end Q473Plus.Effect.FiniteProof
