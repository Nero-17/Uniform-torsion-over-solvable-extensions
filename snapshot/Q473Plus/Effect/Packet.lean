import Q473Plus.Effect.EmptyContact
namespace Q473Plus.Effect.Payload
abbrev ContactCode := List Coeff × Bool × List (Recipe × List Poly)
abbrev HeightCode := Recipe × Recipe
abbrev Packet := HeightCode × HeightCode × ContactCode
abbrev Input := (Coeff × List (EqPatch × Packet)) × (ℕ × (ℤ × ℕ))
abbrev Cut := ℕ × Poly
variable {K S J : Type} [Field K] [NumberField K] [DecidableEq K] [Field S] [Algebra K S]
    [Fintype J] [Encodable J] (A : J → Subalgebra K S)
    {l n : ℕ} (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))
    (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)

def realizesEmbedding (j : J) (x : Fin n → A j) (p : Recipe) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L], ∀ v : A j →ₐ[K] L,
    recipeEval (algebraMap K L α) (List.ofFn fun i => v (x i)) p =
      {List.ofFn fun k => v ((H k).2 j)}

def embeddingRecipe [DecidableEq S] [Encodable K] (j : J) (x : Fin n → A j)
    (full : Algebra.adjoin K (Set.range x) = ⊤) :
    {p : Recipe // realizesEmbedding A H α j x p} := by
  let law := fun k => localFormula x full ((H k).2 j)
  refine ⟨recipe α gen (fun k => (law k).val),?_⟩
  intro L _ _ v
  rw [recipe_eval]
  have e (k) : chartExpression (fun i => v (x i)) (law k).val = v ((H k).2 j) := by
    rw [← expression_map v x,(law k).property]
  simp_rw [e]

def packet [DecidableEq S] [Encodable K] (b c : ℕ) (j : J) (x : Fin n → A j)
    (full : Algebra.adjoin K (Set.range x) = ⊤) :
    {p : Packet // realizesPair A H T α b c j x p.1 ∧ p.2.1 = p.1 ∧
      ∃ r, realizesEmbedding A H α j x r ∧ p.2.2 = ([],true,[(r,[oneEquation])])} := by
  let pair := compilePair A H T α gen b c j x full
  let emb := embeddingRecipe A H α gen j x full
  exact ⟨(pair.val,pair.val,[],true,[(emb.val,[oneEquation])]),
    pair.property,rfl,emb.val,emb.property,rfl⟩

def request (field : Coeff) (patch : EqPatch) (p : Packet) : Input :=
  ((field,[(patch,p)]),(1,(1,2)))

theorem request_index (field : Coeff) (patch : EqPatch) (p : Packet) (i : ℕ) (a : EqPatch × Packet)
    (h : (request field patch p).1.2[i]? = some a) : i = 0 ∧ a = (patch,p) := by
  cases i <;> simp [request] at h ⊢
  exact h.symm
end Q473Plus.Effect.Payload
