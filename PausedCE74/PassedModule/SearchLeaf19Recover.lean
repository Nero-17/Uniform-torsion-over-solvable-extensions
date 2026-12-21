import SearchLeaf19Split

namespace Q473Plus.Effect.FiniteProof.Leaf19
open MvPolynomial
variable {K Ω B I : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem finite_inverse_fibre (E : List (MvPolynomial (B ⊕ I) K))
    (g : MvPolynomial (B ⊕ I) K) (z : B → Ω)
    (fin : Finite {x : I → Ω // (∀ p ∈ E, aeval (Sum.elim z x) p = 0) ∧
      aeval (Sum.elim z x) g ≠ 0}) :
    Finite {v : Option I → Ω // ∀ p ∈ fibre_equations E g z, aeval v p = 0} := by
  let S := {v : Option I → Ω // ∀ p ∈ fibre_equations E g z, aeval v p = 0}
  let T := {x : I → Ω // (∀ p ∈ E, aeval (Sum.elim z x) p = 0) ∧
      aeval (Sum.elim z x) g ≠ 0}
  let v : S → I → Ω := fun t i => t.val (some i)
  have ev (t : S) (p : MvPolynomial (B ⊕ I) K) :
      aeval t.val (specialise z p) = aeval (Sum.elim z (v t)) p := by
    have ht : (fun i => Option.elim i (t.val none) (v t)) = t.val := by
      funext i
      cases i <;> rfl
    rw [← specialise_eval z p (v t) (t.val none),ht]
  have inv (t : S) : t.val none * aeval (Sum.elim z (v t)) g = 1 := by
    have h := t.property (X none * specialise z g - 1) (Set.mem_insert _ _)
    rw [map_sub,map_one,map_mul,aeval_X,ev] at h
    exact sub_eq_zero.mp h
  have nz (t : S) : aeval (Sum.elim z (v t)) g ≠ 0 := by
    intro h
    have bad := inv t
    rw [h,mul_zero] at bad
    exact zero_ne_one bad
  let j : S → T := fun t => ⟨v t,fun p hp => (ev t p).symm.trans
    (t.property _ (Set.mem_insert_of_mem _ ⟨p,hp,rfl⟩)),nz t⟩
  haveI : Finite T := fin
  apply Finite.of_injective j
  intro s t he
  have e : v s = v t := congrArg Subtype.val he
  apply Subtype.ext
  funext i
  cases i with
  | some k => exact congrFun e k
  | none =>
    apply mul_right_cancel₀ (nz t)
    rw [inv t,← e,inv s]

#print axioms finite_inverse_fibre
end Q473Plus.Effect.FiniteProof.Leaf19
