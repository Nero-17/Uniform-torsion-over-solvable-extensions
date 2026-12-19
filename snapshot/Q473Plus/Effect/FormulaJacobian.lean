import Q473Plus.Effect.PatchRelations
import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}

theorem formula_presentation (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (eqs : List (Formula K (Fin n))) (rel : relations x eqs) :
    ∃ P : Algebra.Presentation K R (Fin n) (Fin eqs.length), P.val = x ∧
      ∀ j, P.relation j = (eqs.get j).poly id := by
  have onto : Function.Surjective (aeval (R := K) x) := by
    rwa [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
  let G := Algebra.Generators.ofSurjective x onto
  have e : Set.range (fun j : Fin eqs.length => (eqs.get j).poly id) =
      (fun p : Formula K (Fin n) => p.poly id) '' {p | p ∈ eqs} := by
    ext q
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨eqs.get j,List.get_mem _ _,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨j,rfl⟩
  refine ⟨⟨G,fun j => (eqs.get j).poly id,?_⟩,rfl,fun _ => rfl⟩
  rw [G.ker_eq_ker_aeval_val]
  exact (congrArg Ideal.span e).trans rel.symm

def chartPartial (x : Fin n → R) (i : Fin n) : Formula K (Fin n) → R
  | .coeff _ => 0
  | .var j => if i = j then 1 else 0
  | .sub a b => chartPartial x i a - chartPartial x i b
  | .add a b => chartPartial x i a + chartPartial x i b
  | .mul a b => chartExpression x a * chartPartial x i b + chartExpression x b * chartPartial x i a

theorem chartPartial_eq (x : Fin n → R) (i : Fin n) (p : Formula K (Fin n)) :
    chartPartial x i p = aeval x (pderiv i (p.poly id)) := by
  induction p <;> simp_all [Formula.poly, chartPartial, pderiv_X, expression_aeval,
    Pi.single_apply, eq_comm]
end Q473Plus.Effect.Payload

