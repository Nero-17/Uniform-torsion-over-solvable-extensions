import Q473Plus.Effect.HermannBound
import Q473Plus.Effect.StdLocalSum
import Q473Plus.Effect.StdLocalMembership
import Q473Plus.Effect.StdLocalGenerators
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [Infinite Ω] {m r p : ℕ}

def localMemberTest (one : R)
    (g : Fin m → Formula (R ⊕ (Fin r ⊕ Fin p)) (Fin r))
    (f : Formula (R ⊕ (Fin r ⊕ Fin p)) (Fin r)) : Query R (Fin r ⊕ Fin p) :=
  realize (idealMember (.inl one) (fun i : Fin (m+r) =>
    Sum.elim g (fun j => .mul (.sub (.var j) (.coeff (.inr (.inl j)))) f)
      (finSumFinEquiv.symm i)) f) Empty.elim

set_option maxHeartbeats 2000000 in
theorem localMemberTest_spec (ref : HermannBound Ω) (c : R → k) (one : R) (hc : c one = 1)
    (g : Fin m → Formula (R ⊕ (Fin r ⊕ Fin p)) (Fin r))
    (f : Formula (R ⊕ (Fin r ⊕ Fin p)) (Fin r)) (z : Fin r → Ω) (x : Fin p → Ω) :
    let a := familyCoeff c (Sum.elim z x)
    holds c (localMemberTest one g f) (Sum.elim z x) ↔
      ∃ s : MvPolynomial (Fin r) Ω, eval z s ≠ 0 ∧
        s * f.poly a ∈ Ideal.span (Set.range fun i => (g i).poly a) := by
  intro a
  have ha : a (.inl one) = 1 := by simp [a,familyCoeff,hc]
  rw [localMemberTest,realize_spec,show Sum.elim z x ∘ Empty.elim = (Empty.elim : Empty → Ω)
    from funext (fun j => nomatch j),idealMember_spec ref a _ ha]
  let G := fun i => (g i).poly a
  let H := fun i => (X i - C (z i)) * f.poly a
  have e (i : Fin m ⊕ Fin r) :
      (Sum.elim g (fun j => .mul (.sub (.var j) (.coeff (.inr (.inl j)))) f) i).poly a =
        Sum.elim G H i := by cases i <;> rfl
  simp only [e]
  rw [std_local_sum G H]
  unfold H
  rw [local_generators z (f.poly a)]
  letI := local_eval_maximal z
  exact (std_local_membership (Ideal.span (Set.range G)) (RingHom.ker (eval z)) (f.poly a)).symm
end Q473Plus.Effect.Atlas.Query

