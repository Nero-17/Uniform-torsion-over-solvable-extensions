import Q473Plus.Effect.DimensionDrop

namespace Q473Plus.Effect.Payload
open TopologicalSpace Order

/-- Project the good locus in reverse order, starting with the transferred
domain. Each fibre is taken over the actual image of the preceding open. -/
theorem transferred_projection_drop
    {Y : Type*} [TopologicalSpace Y] [IrreducibleSpace Y]
    {V E : Set Y} (vo : IsOpen V) (vn : V.Nonempty)
    (ec : IsClosed E) (ep : E ≠ Set.univ)
    (X : ℕ → Type*) [∀ i, TopologicalSpace (X i)]
    (n : ℕ) (f : X 0 → Y) (fc : Continuous f) (cover : V ⊆ Set.range f)
    (p : ∀ i, X i → X (i+1)) (po : ∀ i, i < n → IsOpenMap (p i))
    (U : ∀ i, Set (X i)) (init : U 0 = f ⁻¹' Eᶜ)
    (step : ∀ i, i < n → U (i+1) = p i '' U i)
    [IrreducibleSpace (X n)] {d : ℕ} (bd : topologicalKrullDim (X n) ≤ d) :
    (∀ i, i ≤ n → IsOpen (U i) ∧ (U i).Nonempty) ∧
    topologicalKrullDim ↥((U n)ᶜ : Set (X n)) < d ∧
    ∀ i, i < n → ∀ b ∈ U (i+1),
      ∀ [IrreducibleSpace ↥(p i ⁻¹' {b})], ∀ r : ℕ,
        topologicalKrullDim ↥(p i ⁻¹' {b}) ≤ r →
        topologicalKrullDim ↥((Subtype.val ⁻¹' U i : Set ↥(p i ⁻¹' {b}))ᶜ) < r := by
  have en : Eᶜ.Nonempty := Set.nonempty_compl.mpr ep
  obtain ⟨y, hy, he⟩ := nonempty_preirreducible_inter vo ec.isOpen_compl vn en
  obtain ⟨x, hx⟩ := cover hy
  have good : ∀ i, i ≤ n → IsOpen (U i) ∧ (U i).Nonempty := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [init]
      exact ⟨ec.isOpen_compl.preimage fc, x, show f x ∈ Eᶜ by rw [hx]; exact he⟩
    | succ i ih =>
      intro hi
      have lt : i < n := hi
      obtain ⟨ho, hn⟩ := ih (Nat.le_of_lt lt)
      rw [step i lt]
      exact ⟨po i lt _ ho, hn.image _⟩
  refine ⟨good, complement_dim_lt bd (good n le_rfl).1 (good n le_rfl).2, ?_⟩
  intro i hi b hb inst r dim
  rw [step i hi] at hb
  exact fibre_dim_lt (p i) dim (good i (Nat.le_of_lt hi)).1 hb

end Q473Plus.Effect.Payload
