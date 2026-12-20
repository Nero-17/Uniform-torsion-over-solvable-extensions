import Q473Plus.Effect.ChartCount

namespace Q473Plus.Effect.Payload

theorem numericChartPoints {T ι : Type*} [Fintype ι] {X : ι → Type*}
    (Z : Set T) (j : ∀ i, X i → T) (points : ∀ i, Set (X i))
    (cover : ∀ z ∈ Z, ∃ i, ∃ x ∈ points i, j i x = z)
    (bound : ι → ℕ) (finite : ∀ i, (points i).Finite)
    (count : ∀ i, (points i).ncard ≤ bound i) :
    Z.Finite ∧ Z.ncard ≤ ∑ i, bound i := by
  classical
  let images := fun i => (finite i).toFinset.image (j i)
  have sub : Z ⊆ (↑(Finset.univ.biUnion images) : Set T) := by
    intro z hz
    obtain ⟨i,x,hx,rfl⟩ := cover z hz
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨x, (finite i).mem_toFinset.mpr hx, rfl⟩⟩
  have hf := (Finset.finite_toSet (Finset.univ.biUnion images)).subset sub
  refine ⟨hf, ?_⟩
  calc
    Z.ncard ≤ (↑(Finset.univ.biUnion images) : Set T).ncard :=
      Set.ncard_le_ncard sub (Finset.finite_toSet _)
    _ = (Finset.univ.biUnion images).card := Set.ncard_coe_finset _
    _ ≤ ∑ i, (images i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ i, bound i := by
      refine Finset.sum_le_sum fun i _ => ?_
      change ((finite i).toFinset.image (j i)).card ≤ bound i
      apply Finset.card_image_le.trans
      rw [← Set.ncard_coe_finset, (finite i).coe_toFinset]
      exact count i

theorem numericChart {T ι : Type*} [Fintype ι] {X : ι → Type*}
    (Z : Set T) (j : ∀ i, X i → T)
    (cover : ∀ z ∈ Z, ∃ i x, j i x = z)
    (bound : ι → ℕ) (finite : ∀ i, (j i ⁻¹' Z).Finite)
    (count : ∀ i, (j i ⁻¹' Z).ncard ≤ bound i) :
    Z.Finite ∧ Z.ncard ≤ ∑ i, bound i := by
  refine numericChartPoints Z j (fun i => j i ⁻¹' Z) ?_ bound finite count
  intro z hz
  obtain ⟨i,x,rfl⟩ := cover z hz
  exact ⟨i,x,hz,rfl⟩

end Q473Plus.Effect.Payload

