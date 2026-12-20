import Q473Plus.Effect.CoordinateBind
import Q473Plus.Effect.ContactPacket

namespace Q473Plus.Effect.Payload
open Atlas

variable {K S J : Type} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
    [Field S] [Algebra K S] [DecidableEq S] [Fintype J] [Encodable J] {n m l d : ℕ}
    (test : Formula K (Fin n) → Bool) (G : Fin m → FractionPair K n)
    (X : Fin l → FractionPair K n) (Y : J → FractionPair K n)
    (U : Fin d → FractionPair K n) (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)

def compilePairCode (b c : ℕ) (hit : heightRecipeHit test G X Y b c) : Recipe × Recipe :=
  let f := heightRecipeCode test G X Y b c hit
  (orderedRecipe α gen f.1, orderedRecipe α gen f.2)

def contactPacketHit (b c : ℕ) : Prop :=
  heightRecipeHit test G X Y b c ∧ ∀ i, ∃ p, localFormulaCheck test G (U i) p = true

def contactPacketCode (b c : ℕ) (hit : contactPacketHit test G X Y U b c) : Packet :=
  let pair := compilePairCode test G X Y α gen b c hit.1
  (pair,pair,[],true,[(coordinateCode test G U α gen hit.2,[oneEquation])])

variable (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra K S) (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))
    (b c : ℕ) (j : J) (x : Fin m → A j) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (hg : ∀ i, representsFraction v (G i) (x i : S))
    (hx : ∀ i, representsFraction v (X i) ((H i).2 j : S))
    (hy : ∀ i, representsFraction v (Y i) ((T i).2 j : S))

include hz hg hx hy in
set_option maxHeartbeats 800000 in
theorem compilePairCode_correct :
    ∃ hit : heightRecipeHit test G X Y b c,
      compilePairCode test G X Y α gen b c hit = (compilePair A H T α gen b c j x full).val := by
  obtain ⟨hit,eq⟩ := heightRecipeCode_correct test G X Y v hz A H T b c j x full hg hx hy
  refine ⟨hit,?_⟩
  unfold compilePairCode
  rw [eq]
  unfold compilePair
  cases heightRecipe A H T b c j x full
  rfl

include hz hg hx hy in
set_option maxHeartbeats 800000 in
theorem contactPacketCode_correct (u : Fin d → A j)
    (hu : ∀ i, representsFraction v (U i) (u i : S)) :
    ∃ hit : contactPacketHit test G X Y U b c,
      contactPacketCode test G X Y U α gen b c hit =
        (contactPacket A H T α gen b c j x full u).val := by
  obtain ⟨hit,eq⟩ := compilePairCode_correct test G X Y α gen v hz A H T b c j x full hg hx hy
  obtain ⟨ok,e⟩ := coordinateCode_correct test G U α gen v hz (A j) x full u hg hu
  refine ⟨⟨hit,ok⟩,?_⟩
  unfold contactPacketCode
  rw [eq,e] <;> rfl

end Q473Plus.Effect.Payload

