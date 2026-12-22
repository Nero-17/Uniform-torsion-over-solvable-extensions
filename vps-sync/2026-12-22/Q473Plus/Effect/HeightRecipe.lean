import Q473Plus.Effect.SingleChartSolver
namespace Q473Plus.Effect
open Atlas Height
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {n : ℕ}

def localFormula [DecidableEq R] [Encodable K] (x : Fin n → R)
    (full : Algebra.adjoin K (Set.range x) = ⊤) (y : R) :
    {p : Formula K (Fin n) // chartExpression x p = y} := by
  let decode := fun k => (Encodable.decode (α := Formula K (Fin n)) k).getD (.coeff 0)
  have onto : Function.Surjective decode := fun p => ⟨Encodable.encode p,by simp [decode]⟩
  have hit : ∃ p : Formula K (Fin n), decide (chartExpression x p = y) = true := by
    obtain ⟨k,hk⟩ := chartEnum_onto x full y
    exact ⟨decode k,decide_eq_true hk⟩
  let sol := certificate decode onto _ hit
  exact ⟨sol.val,of_decide_eq_true sol.property⟩

variable {S J : Type} [Field S] [Algebra K S] (A : J → Subalgebra K S)
    {l : ℕ} (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))

abbrev HeightRecipe (K J : Type) (n l b c : ℕ) :=
  ((Fin (b+c) → Fin l) → Formula K (Fin n)) × (J × Fin l → Formula K (Fin n))

def heightRecipe [DecidableEq S] [Encodable K] (b c : ℕ) (j : J) (x : Fin n → A j)
    (full : Algebra.adjoin K (Set.range x) = ⊤) :
    {p : HeightRecipe K J n l b c //
      ∀ (L : Type) [Field L] [Algebra K L], ∀ v : A j →ₐ[K] L,
        (∀ w, chartExpression (fun i => v (x i)) (p.1 w) = ∏ k, v ((H (w k)).2 j)) ∧
        (∀ z, chartExpression (fun i => v (x i)) (p.2 z) =
          v ((T z.1).2 j) * v ((H z.2).2 j)^c)} := by
  let pos := fun w : Fin (b+c) → Fin l => localFormula x full (∏ k, (H (w k)).2 j)
  let neg := fun z : J × Fin l => localFormula x full ((T z.1).2 j * (H z.2).2 j ^ c)
  refine ⟨(fun w => (pos w).val,fun z => (neg z).val),?_⟩
  intro L _ _ v
  constructor
  · intro w
    rw [← expression_map v x,(pos w).property,map_prod]
  · intro z
    rw [← expression_map v x,(neg z).property,map_mul,map_pow]
end Q473Plus.Effect
