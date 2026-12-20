import CommonEnteredCount
namespace Q473Plus.Effect.FiniteProof.Extend19
variable {α β ι : Type} [DecidableEq β] [DecidableEq ι] [Encodable β] [Encodable ι]
    (eqs neq : α → List (EquationCode (β ⊕ ι)))
    (N : ℕ → ℕ) (layer : α → ℕ)

def inside : α → Instruction (ℕ ⊕ α) → ℕ → Bool
  | a, .split (.inr b) (.inr d), t => layerCheck eqs neq N layer a (.split b d) t
  | a, .extend (.inr b), t => layerCheck eqs neq N layer a (.extend b) t
  | _, _, _ => false

theorem insideSound (F : ℕ → Type) [∀ n, Field (F n)]
    (c : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1))
    (occ : ℕ ⊕ α → ℕ → Prop)
    (same : ∀ a, occ (.inr a) = layerOccurs eqs neq F c f N layer a)
    (a : α) (u : Instruction (ℕ ⊕ α)) (t : ℕ)
    (h : inside eqs neq N layer a u t = true)
    (k : ℕ) (hk : layerOccurs eqs neq F c f N layer a k) :
    sampleCheck occ k u := by
  cases u with
  | split b d =>
    cases b with
    | inl => simp [inside] at h
    | inr b =>
      cases d with
      | inl => simp [inside] at h
      | inr d =>
        have hit := layerCheckSound eqs neq F c f N layer a (.split b d) t h k hk
        simpa only [sampleCheck,same] using hit
  | extend b =>
    cases b with
    | inl => simp [inside] at h
    | inr b =>
      rw [sampleCheck,same]
      exact layerCheckSound eqs neq F c f N layer a (.extend b) t h k hk
  | _ => simp [inside] at h
#print axioms insideSound
end Q473Plus.Effect.FiniteProof.Extend19