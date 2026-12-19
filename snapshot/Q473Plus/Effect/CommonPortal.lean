import Q473Plus.Effect.AffineSolver
namespace Q473Plus.Effect
open Atlas
variable {K S L : Type} [Field K] [Field S] [Algebra K S] [Field L] [Algebra K L]
    {n : ℕ}

theorem expression_map {R : Type} [CommRing R] [Algebra K R]
    (v : R →ₐ[K] L) (x : Fin n → R) (p : Formula K (Fin n)) :
    v (chartExpression x p) = chartExpression (fun i => v (x i)) p := by
  induction p <;> simp_all [chartExpression]

def expressionCode [DecidableEq S] [Encodable K] (x : Fin n → S)
    (y : S) (hy : y ∈ Algebra.adjoin K (Set.range x)) :
    {p : Formula K (Fin n) // chartExpression x p = y} := by
  let decode := fun k => (Encodable.decode (α := Formula K (Fin n)) k).getD (.coeff 0)
  have onto : Function.Surjective decode := fun p => ⟨Encodable.encode p,by simp [decode]⟩
  have hit : ∃ p : Formula K (Fin n), chartExpression x p = y := by
    induction hy using Algebra.adjoin_induction with
    | mem a ha => obtain ⟨i,rfl⟩ := ha; exact ⟨.var i,rfl⟩
    | algebraMap a => exact ⟨.coeff a,rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨u,rfl⟩ := ha
      obtain ⟨v,rfl⟩ := hb
      exact ⟨.add u v,rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨u,rfl⟩ := ha
      obtain ⟨v,rfl⟩ := hb
      exact ⟨.mul u v,rfl⟩
  let sol := certificate decode onto (fun p => decide (chartExpression x p = y))
    (by simpa using hit)
  exact ⟨sol.val,of_decide_eq_true sol.property⟩

def fractionCode [DecidableEq S] [Encodable K] (x : Fin n → S)
    (B : Subalgebra K S) [IsFractionRing B S] (coord : B = Algebra.adjoin K (Set.range x))
    (y : S) : {p : Formula K (Fin n) × Formula K (Fin n) //
      chartExpression x p.2 ≠ 0 ∧ y * chartExpression x p.2 = chartExpression x p.1} := by
  let decode := fun k => (Encodable.decode (α := Formula K (Fin n) × Formula K (Fin n)) k).getD
    (.coeff 0,.coeff 0)
  have onto : Function.Surjective decode := fun p => ⟨Encodable.encode p,by simp only
    [decode,Encodable.encodek,Option.getD_some]⟩
  let check := fun p : Formula K (Fin n) × Formula K (Fin n) =>
    decide (chartExpression x p.2 ≠ 0 ∧ y * chartExpression x p.2 = chartExpression x p.1)
  have hit : ∃ p, check p = true := by
    obtain ⟨⟨u,v⟩,e⟩ := IsLocalization.surj (nonZeroDivisors B) y
    have hv : (v.val : S) ≠ 0 := by
      exact fun bad => (mem_nonZeroDivisors_iff_ne_zero.mp v.property) (Subtype.ext bad)
    obtain ⟨a,ha⟩ := expressionCode x u (by rw [← coord]; exact u.property)
    obtain ⟨b,hb⟩ := expressionCode x v.val (by rw [← coord]; exact v.val.property)
    refine ⟨(a,b),?_⟩
    simp only [check,decide_eq_true_eq,ha,hb]
    exact ⟨hv,e⟩
  let sol := certificate decode onto check hit
  exact ⟨sol.val,of_decide_eq_true sol.property⟩
end Q473Plus.Effect
