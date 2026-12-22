import Q473Plus.Effect.CommonPortal
import Q473Plus.Effect.ChartEnumeration
namespace Q473Plus.Effect.Payload
open Atlas
variable {K R F : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
  [Field F] [Algebra K F] [Algebra R F] [IsScalarTower K R F] [IsFractionRing R F]
  [Encodable K] [DecidableEq F] {n : ℕ}

def chartQuotient (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤) (y : F) :
    {p : Formula K (Fin n) × Formula K (Fin n) //
      chartExpression (algebraMap R F ∘ x) p.2 ≠ 0 ∧
      y = chartExpression (algebraMap R F ∘ x) p.1 / chartExpression (algebraMap R F ∘ x) p.2} := by
  let decode := fun k => (Encodable.decode (α := Formula K (Fin n) × Formula K (Fin n)) k).getD
    (.coeff 0,.coeff 0)
  have onto : Function.Surjective decode := fun p => ⟨Encodable.encode p,by simp only
    [decode,Encodable.encodek,Option.getD_some]⟩
  let check := fun p : Formula K (Fin n) × Formula K (Fin n) =>
    decide (chartExpression (algebraMap R F ∘ x) p.2 ≠ 0 ∧
      y = chartExpression (algebraMap R F ∘ x) p.1 / chartExpression (algebraMap R F ∘ x) p.2)
  have rep (r : R) : ∃ p : Formula K (Fin n),
      chartExpression (algebraMap R F ∘ x) p = algebraMap R F r := by
    obtain ⟨i,hi⟩ := chartEnum_onto x full r
    let p := (Encodable.decode (α := Formula K (Fin n)) i).getD (.coeff 0)
    exact ⟨p,(expression_map (IsScalarTower.toAlgHom K R F) x p).symm.trans
      (congrArg (algebraMap R F) hi)⟩
  have hit : ∃ p, check p = true := by
    obtain ⟨⟨u,v⟩,e⟩ := IsLocalization.surj (nonZeroDivisors R) y
    have hv : algebraMap R F v.val ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp v.property)
    obtain ⟨a,ha⟩ := rep u
    obtain ⟨b,hb⟩ := rep v.val
    refine ⟨(a,b),?_⟩
    simp only [check,decide_eq_true_eq,ha,hb]
    exact ⟨hv,(eq_div_iff hv).mpr e⟩
  let sol := certificate decode onto check hit
  exact ⟨sol.val,of_decide_eq_true sol.property⟩
end Q473Plus.Effect.Payload

