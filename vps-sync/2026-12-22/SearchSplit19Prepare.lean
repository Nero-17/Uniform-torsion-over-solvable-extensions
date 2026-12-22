import CommonPrepareSteps
import SearchSplit19List

namespace Q473Plus.Effect.FiniteProof
variable {α : Type} [DecidableEq α] [Encodable α]
    {verify : α → Instruction α → ℕ → Bool} {good : α → Prop} {rank : α → ℕ × ℕ}
    {bound : ℕ × ℕ}

theorem Preparation.split19Chain (label : List α → α) (xs : List α)
    (ok : ∀ (pre : List α) (a : α) (tail : List α), xs = pre ++ a :: tail →
      ∃ t, verify (label (a :: tail)) (.split a (label tail)) t = true)
    (leaves : ∀ a ∈ xs, Preparation verify good rank bound a)
    (empty : Preparation verify good rank bound (label [])) :
    Preparation verify good rank bound (label xs) := by
  induction xs with
  | nil => exact empty
  | cons a xs ih =>
    obtain ⟨t, yes⟩ := ok [] a xs rfl
    apply Preparation.split yes (leaves a List.mem_cons_self)
    refine ih ?_ (fun y hy => leaves y (List.mem_cons_of_mem _ hy))
    intro pre b tail eq
    exact ok (a :: pre) b tail (by simp [eq])

theorem Preparation.split19Charts (label : List α → α) (xs : List α)
    (ticket : α → α → α → ℕ)
    (ok : split19Labels label (fun p a b => verify p (.split a b) (ticket p a b)) xs = true)
    (charts : α → List α)
    (localTest : ∀ a ∈ xs, ∃ t, verify a (.restrict (charts a)) t = true)
    (each : ∀ a ∈ xs, ∀ y ∈ charts a, Preparation verify good rank bound y)
    (empty : ∃ t, verify (label []) (.leaf 0) t = true) :
    Preparation verify good rank bound (label xs) := by
  obtain ⟨t, yes⟩ := empty
  refine Preparation.split19Chain label xs ?_ ?_ (Preparation.leaf yes)
  · intro pre a tail eq
    exact ⟨_,(split19Labels_spec _ _ _).mp ok pre a tail eq⟩
  · intro a ha
    obtain ⟨u, hu⟩ := localTest a ha
    exact Preparation.restrict hu (each a ha)

#print axioms Preparation.split19Chain
#print axioms Preparation.split19Charts
end Q473Plus.Effect.FiniteProof
