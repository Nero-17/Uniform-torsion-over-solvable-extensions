import TateNative74Open
namespace Q473Plus.Cad.Fiber7
variable {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U]

theorem compactIndex76 (V : Subgroup U) (hV : IsOpen (V : Set U)) : V.FiniteIndex := by
  classical
  let C : U → Set U := fun a => {x | a⁻¹ * x ∈ V}
  have hopen : ∀ a, IsOpen (C a) := fun _ => hV.preimage (continuous_const.mul continuous_id)
  have hcover : Set.univ ⊆ ⋃ a, C a := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, by change x⁻¹ * x ∈ V; simp⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover C hopen hcover
  let q : ↥s → U ⧸ V := fun a => QuotientGroup.mk a.val
  have hsur : Function.Surjective q := by
    intro y
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨has, hx⟩ := Set.mem_iUnion.mp ha
    refine ⟨⟨a, has⟩, ?_⟩
    change (QuotientGroup.mk a : U ⧸ V) = QuotientGroup.mk x
    exact QuotientGroup.eq.mpr hx
  letI : Finite (U ⧸ V) := Finite.of_surjective q hsur
  exact ⟨by change Nat.card (U ⧸ V) ≠ 0; exact Nat.card_pos.ne'⟩

theorem compactSmall76 (t : Finset U)
    (ht : Dense (Subgroup.closure (↑t : Set U) : Set U)) (d : ℕ) :
    {V : Subgroup U | IsOpen (V : Set U) ∧ V.index ≤ d}.Finite := by
  apply (openSmall74 t ht d).subset
  intro V hV
  exact ⟨hV.1, compactIndex76 V hV.1, hV.2⟩

theorem compactImage76 (t : Finset U)
    (ht : Dense (Subgroup.closure (↑t : Set U) : Set U)) (d : ℕ)
    {ι : Type} (V : ι → Subgroup U) (ho : ∀ i, IsOpen (V i : Set U))
    (hi : ∀ i, (V i).index ≤ d) : (Set.range V).Finite := by
  apply (compactSmall76 t ht d).subset
  rintro _ ⟨i, rfl⟩
  exact ⟨ho i, hi i⟩
end Q473Plus.Cad.Fiber7
