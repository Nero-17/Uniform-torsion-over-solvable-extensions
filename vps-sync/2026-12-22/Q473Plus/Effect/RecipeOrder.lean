import Q473Plus.Effect.RecipeLists
namespace Q473Plus.Effect.Payload
open Atlas Height

def order (I : Type) [Fintype I] [Encodable I] : Fin (Fintype.card I) ≃ I := by
  letI : LinearOrder I := LinearOrder.lift' Encodable.encode Encodable.encode_injective
  exact (Finset.univ.orderIsoOfFin (Finset.card_univ : (Finset.univ : Finset I).card =
    Fintype.card I)).toEquiv.trans ⟨Subtype.val,fun i => ⟨i,Finset.mem_univ i⟩,fun _ => rfl,fun _ => rfl⟩

variable {K L I : Type} [Field K] [NumberField K] [DecidableEq K]
    [Field L] [Algebra K L] (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)
    [Fintype I] [Encodable I] {n : ℕ}

def orderedRecipe (f : I → Formula K (Fin n)) : Recipe :=
  recipe α gen (f ∘ order I)

theorem ordered_eval (x : Fin n → L) (f : I → Formula K (Fin n)) :
    recipeEval (algebraMap K L α) (List.ofFn x) (orderedRecipe α gen f) =
      {List.ofFn (fun i => chartExpression x (f (order I i)))} :=
  recipe_eval α gen x _

theorem ordered_height (v : I → K) : logHeight (fun i => v (order I i)) = logHeight v :=
  logHeight_comp_equiv (order I) v

theorem ordered_ne (v : I → L) (hv : v ≠ 0) :
    (fun i => v (order I i)) ≠ 0 := by
  intro h
  apply hv
  funext i
  obtain ⟨j,rfl⟩ := (order I).surjective i
  exact congrFun h j
end Q473Plus.Effect.Payload
