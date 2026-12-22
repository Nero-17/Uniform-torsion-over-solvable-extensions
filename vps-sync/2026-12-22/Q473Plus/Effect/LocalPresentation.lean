import Q473Plus.Effect.RecipeOrder
namespace Q473Plus.Effect.Payload
open Atlas Height
variable {K S J : Type} [Field K] [NumberField K] [DecidableEq K] [Field S] [Algebra K S]
    [Fintype J] [Encodable J] (A : J → Subalgebra K S)
    {l n : ℕ} (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))
    (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)

def realizesPair (b c : ℕ) (j : J) (x : Fin n → A j) (p : Recipe × Recipe) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L], ∀ v : A j →ₐ[K] L,
    let xs := List.ofFn fun i => v (x i)
    let β := algebraMap K L α
    recipeEval β xs p.1 =
      {List.ofFn (fun w => ∏ k, v ((H (order (Fin (b+c) → Fin l) w k)).2 j))} ∧
    recipeEval β xs p.2 =
      {List.ofFn (fun z => v ((T (order (J × Fin l) z).1).2 j) *
        v ((H (order (J × Fin l) z).2).2 j)^c)}

def compilePair [DecidableEq S] [Encodable K] (b c : ℕ) (j : J) (x : Fin n → A j)
    (full : Algebra.adjoin K (Set.range x) = ⊤) :
    {p : Recipe × Recipe // realizesPair A H T α b c j x p} := by
  obtain ⟨f,hf⟩ := heightRecipe A H T b c j x full
  refine ⟨(orderedRecipe α gen f.1,orderedRecipe α gen f.2),?_⟩
  intro L _ _ v
  obtain ⟨hp,hn⟩ := hf L v
  constructor
  · rw [ordered_eval]
    simp_rw [hp]
  · rw [ordered_eval]
    simp_rw [hn]

theorem height_order (b c : ℕ) (j : J) (v : A j →ₐ[K] K) :
    logHeight (fun w => ∏ k, v ((H (order (Fin (b+c) → Fin l) w k)).2 j)) -
    logHeight (fun z => v ((T (order (J × Fin l) z).1).2 j) *
        v ((H (order (J × Fin l) z).2).2 j)^c) = pairHeight A H T b c j v := by
  exact congrArg₂ (· - ·)
    (ordered_height (fun w : Fin (b+c) → Fin l => ∏ k, v ((H (w k)).2 j)))
    (ordered_height (fun z : J × Fin l => v ((T z.1).2 j) * v ((H z.2).2 j)^c))
end Q473Plus.Effect.Payload
