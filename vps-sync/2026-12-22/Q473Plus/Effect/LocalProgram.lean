import Q473Plus.Effect.RefineEquations
namespace Q473Plus.Effect.Payload
open Atlas
variable {K S : Type} [Field K] [Field S] [Algebra K S] {n : ℕ}

def localPresentation [DecidableEq S] [Encodable K]
    (A B : Subalgebra K S) (x : Fin n → S) (b : B) (nz : (b : S) ≠ 0)
    (hB : B = Algebra.adjoin K (Set.range x))
    (hA : A = Algebra.adjoin K (insert (b : S)⁻¹ (B : Set S)))
    (E : List (Formula K (Fin n))) (rel : relations x E) :
    Σ y : Fin (n+1) → A, {eqs : List (Formula K (Fin (n+1))) //
      (∀ i, (y i : S) = Fin.cons (α := fun _ => S) (b : S)⁻¹ x i) ∧
      Algebra.adjoin K (Set.range y) = ⊤ ∧ relations y eqs} := by
  let z := Fin.cons (α := fun _ => S) (b : S)⁻¹ x
  have gen : ∃ y : Fin (n+1) → A, (∀ i, (y i : S) = z i) ∧
      Algebra.adjoin K (Set.range y) = ⊤ := explicit_chart A B x _ hB hA
  have mem (i) : z i ∈ A := by
    obtain ⟨y,hy,_⟩ := gen
    rw [← hy]
    exact (y i).property
  let y := fun i => (⟨z i,mem i⟩ : A)
  let f := expressionCode (K := K) x b (by rw [← hB];exact b.property)
  refine ⟨y,refineEquations E f.val,fun _ => rfl,?_,?_⟩
  · obtain ⟨w,hw,full⟩ := gen
    exact (show w = y from funext fun i => Subtype.ext (hw i)) ▸ full
  · rw [relations_field,relations,refined_polys]
    refine inverse_kernel x _ (fun i => by simp [y,z]) _ ?_ _ rel
    rw [expression_aeval,f.property]
    exact mul_inv_cancel₀ nz
end Q473Plus.Effect.Payload
