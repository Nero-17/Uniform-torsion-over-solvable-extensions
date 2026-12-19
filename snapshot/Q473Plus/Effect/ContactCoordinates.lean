import Q473Plus.Effect.AllCoordinates
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {K S I : Type} [Field K] [NumberField K] [DecidableEq K]
    [Field S] [Algebra K S] {n l : ℕ} {X : Scheme.{0}} [IsIntegral X]
    (A : Subalgebra K S) (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)
    (x : Fin n → A) (full : Algebra.adjoin K (Set.range x) = ⊤)

def coordinateRecipe [DecidableEq S] [Encodable K] (gen : IntermediateField.adjoin ℚ {α} = ⊤) (full : Algebra.adjoin K (Set.range x) = ⊤) (u : Fin l → A) :
    {r : Recipe // ∀ (L : Type) [Field L] [Algebra K L], ∀ v : A →ₐ[K] L,
      recipeEval (algebraMap K L α) (List.ofFn fun i => v (x i)) r =
        {List.ofFn fun i => v (u i)}} := by
  let law := fun i => localFormula x full (u i)
  refine ⟨recipe α gen (fun i => (law i).val),?_⟩
  intro L _ _ v
  rw [recipe_eval]
  have e (i) : chartExpression (fun j => v (x j)) (law i).val = v (u i) := by
    rw [← expression_map v x,(law i).property]
  simp_rw [e]

theorem contact_coordinates (g : X ⟶ projective I) (j : Spec (CommRingCat.of A) ⟶ X)
    (k : live g) (hk : ⊤ ≤ j ⁻¹ᵁ projectiveOpen g k) (e : Fin l ≃ I)
    (u : Fin l → A) (hu : ∀ i, u i = chartScalar j hk (allRatio g (e i) k))
    (r : Recipe) (hr : ∀ (L : Type) [Field L] [Algebra K L], ∀ v : A →ₐ[K] L,
      recipeEval (algebraMap K L α) (List.ofFn fun i => v (x i)) r =
        {List.ofFn fun i => v (u i)}) (L : Type) [Field L] [Algebra K L] (v : A →ₐ[K] L) :
    let outputs := recipeEval (algebraMap K L α) (List.ofFn fun i => v (x i)) r
    outputs.Nonempty ∧ ∀ ys ∈ outputs, ∃ w : Fin l → L,
      hasCoordinates (chartPoint j v ≫ g) (w ∘ e.symm) ∧ List.ofFn w = ys := by
  dsimp only
  rw [hr]
  refine ⟨Set.singleton_nonempty _,?_⟩
  rintro _ rfl
  refine ⟨fun i => v (u i),?_,rfl⟩
  have h : (fun i => v (u i)) ∘ e.symm =
      fun i => chartScalar (chartPoint j v) (in_chart j v hk) (allRatio g i k) := by
    funext i
    simp only [Function.comp_apply,hu,e.apply_symm_apply]
    exact (affine_value j v hk _).symm
  rw [h]
  exact all_coordinates g _ k _
end Q473Plus.Effect.Payload
