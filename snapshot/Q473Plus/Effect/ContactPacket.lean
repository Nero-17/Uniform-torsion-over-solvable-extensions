import Q473Plus.Effect.AtlasContact
namespace Q473Plus.Effect.Payload
variable {K S J : Type} [Field K] [NumberField K] [DecidableEq K] [Field S] [Algebra K S]
    [Fintype J] [Encodable J] (A : J → Subalgebra K S)
    {l n m : ℕ} (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))
    (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)

def realizesCoordinates (j : J) (x : Fin m → A j) (u : Fin n → A j) (r : Recipe) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L], ∀ v : A j →ₐ[K] L,
    recipeEval (algebraMap K L α) (List.ofFn fun i => v (x i)) r =
      {List.ofFn fun i => v (u i)}

def contactPacket [DecidableEq S] [Encodable K] (b c : ℕ) (j : J) (x : Fin m → A j)
    (full : Algebra.adjoin K (Set.range x) = ⊤) (u : Fin n → A j) :
    {p : Packet // realizesPair A H T α b c j x p.1 ∧ p.2.1 = p.1 ∧
      ∃ r, realizesCoordinates A α j x u r ∧ p.2.2 = ([],true,[(r,[oneEquation])])} := by
  let pair := compilePair A H T α gen b c j x full
  let emb := coordinateRecipe (A j) α x gen full u
  exact ⟨(pair.val,pair.val,[],true,[(emb.val,[oneEquation])]),
    pair.property,rfl,emb.val,emb.property,rfl⟩
end Q473Plus.Effect.Payload
