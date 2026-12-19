import Q473Plus.Effect.Multiplier
import Q473Plus.Effect.QuerySpecialization
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n m : ℕ}

def memberQuery (one : R) (D : ℕ) (g : Fin m → Formula R (Fin n)) (p : Formula R (Fin n)) :
    Query R Empty :=
  .some (m * ((D+1)^n)) (.all n (.atom (.zero (.sub
    (matrixSum one fun j => .mul
      (multiplier one D (fun i => Sum.inr (Sum.inl (finProdFinEquiv (j,i)))) Sum.inl)
      ((g j).relabel Sum.inl))
    (p.relabel Sum.inl)))))

theorem memberQuery_spec [Infinite Ω] (c : R → Ω) (one : R) (hc : c one = 1) (D : ℕ)
    (g : Fin m → Formula R (Fin n)) (p : Formula R (Fin n)) :
    holds c (memberQuery one D g p) (Empty.elim : Empty → Ω) ↔
      ∃ u : Fin m → Fin ((D+1)^n) → Ω,
        ∑ j, coefficientPolynomial n D (u j) * (g j).poly c = p.poly c := by
  let y := fun (a : Fin (m * ((D+1)^n)) → Ω) (j : Fin m) (i : Fin ((D+1)^n)) =>
    a (finProdFinEquiv (j,i))
  have eq (a : Fin (m * ((D+1)^n)) → Ω) (x : Fin n → Ω) :
      let z := Sum.elim x (Sum.elim a (Empty.elim : Empty → Ω))
      ∀ j : Fin m, aeval z ((multiplier one D
        (fun i => Sum.inr (Sum.inl (finProdFinEquiv (j,i)))) (Sum.inl : Fin n → _)).poly c) =
          eval x (coefficientPolynomial n D (y a j)) := by
    intro z j
    exact multiplier_eval c one hc z _ _
  simp only [memberQuery,holds,Test.holds,Formula.poly,map_sub,sub_eq_zero,matrixSum_spec,
    map_mul,eq,Formula.eval_relabel,Function.comp_def,Sum.elim_inl]
  have ev (x : Fin n → Ω) (q : MvPolynomial (Fin n) Ω) : aeval x q = eval x q := by
    rw [aeval_eq_eval]
  simp only [ev]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨y a,MvPolynomial.funext fun x => ?_⟩
    rw [map_sum]
    simp only [map_mul]
    exact h x
  · rintro ⟨u,h⟩
    let a := fun i => u (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    have e : y a = u := by funext j i; simp only [y,a,Equiv.symm_apply_apply]
    refine ⟨a,fun x => ?_⟩
    have hx := congrArg (eval x) h
    simpa only [map_sum,map_mul,← e] using hx
end Q473Plus.Effect.Atlas.Query
