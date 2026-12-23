import Mathlib

namespace Q473.DenseTower2775

variable {G D : Type*} [Group G] [Group D] [TopologicalSpace D]
  [IsTopologicalGroup D] (ρ : G →* D) (hd : DenseRange ρ)

include hd in
theorem hit (K : Subgroup D) (ho : IsOpen (K : Set D)) (x y : D) :
    ∃ g : G, y⁻¹ * (ρ g * x) ∈ K := by
  have hc : Continuous (fun z : D => y⁻¹ * (z * x)) :=
    continuous_const.mul (continuous_id.mul continuous_const)
  have hm : y * x⁻¹ ∈ (fun z : D => y⁻¹ * (z * x)) ⁻¹' (K : Set D) := by
    change y⁻¹ * (y * x⁻¹ * x) ∈ K
    simp
  obtain ⟨z, hz, g, rfl⟩ := (mem_closure_iff.mp (hd (y * x⁻¹))) _ (ho.preimage hc) hm
  exact ⟨g, hz⟩

include hd in
theorem transitive (K : Subgroup D) (ho : IsOpen (K : Set D))
    (u v : D ⧸ K) : ∃ g : G, ρ g • u = v := by
  induction u using Quotient.inductionOn with
  | _ x =>
    induction v using Quotient.inductionOn with
    | _ y =>
      obtain ⟨g, hg⟩ := hit ρ hd K ho x y
      refine ⟨g, Eq.symm ?_⟩
      change (QuotientGroup.mk y : D ⧸ K) = QuotientGroup.mk (ρ g * x)
      exact QuotientGroup.eq.mpr hg

include hd in
theorem simultaneous {b : ℕ} (K : ℕ → Subgroup D)
    (ho : ∀ j, b ≤ j → IsOpen (K j : Set D))
    (down : ∀ i j, b ≤ i → i ≤ j → K j ≤ K i)
    (s : Finset ℕ) (hs : ∀ i ∈ s, b ≤ i) (y : ℕ → D)
    (compatible : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → (y i)⁻¹ * y j ∈ K i) :
    ∃ g : G, ∀ i ∈ s, (QuotientGroup.mk (ρ g) : D ⧸ K i) = QuotientGroup.mk (y i) := by
  by_cases h : s.Nonempty
  · let j := s.max' h
    have hj : j ∈ s := s.max'_mem h
    obtain ⟨g, hg⟩ := hit ρ hd (K j) (ho j (hs j hj)) 1 (y j)
    rw [mul_one] at hg
    refine ⟨g, fun i hi => Eq.symm (QuotientGroup.eq.mpr ?_)⟩
    have hij : i ≤ j := Finset.le_max' s i hi
    have hm := (K i).mul_mem (compatible i hi j hj hij) (down i j (hs i hi) hij hg)
    simpa only [mul_assoc, mul_inv_cancel_left] using hm
  · exact ⟨1, fun i hi => (h ⟨i, hi⟩).elim⟩

end Q473.DenseTower2775
