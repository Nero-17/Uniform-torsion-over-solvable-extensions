import M12

namespace Q473Plus.Audit.P01

variable {G : Type*} [Group G]

theorem index_of_cover (H : Subgroup G) (s : Finset G)
    (cover : ∀ x : G, ∃ g ∈ s, g⁻¹ * x ∈ H) :
    H.FiniteIndex ∧ H.index ≤ s.card := by
  classical
  let f : ↥s → G ⧸ H := fun g => QuotientGroup.mk g.val
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨g, hg, hx⟩ := cover x
    exact ⟨⟨g, hg⟩, QuotientGroup.eq.mpr hx⟩
  letI : Finite (G ⧸ H) := Finite.of_surjective f hf
  letI := Fintype.ofFinite (G ⧸ H)
  refine ⟨⟨show Nat.card (G ⧸ H) ≠ 0 from Nat.card_pos.ne'⟩, ?_⟩
  change Nat.card (G ⧸ H) ≤ s.card
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_coe] using Fintype.card_le_of_surjective f hf

theorem range_from_cover [TopologicalSpace G] [IsTopologicalGroup G]
    {r : ℕ} (s : Fin r → G) (hd : Dense (Subgroup.closure (Set.range s) : Set G))
    {P : Type*} (image : P → Subgroup G) (ho : ∀ x, IsOpen (image x : Set G))
    (B : ℕ) (reps : P → Finset G) (size : ∀ x, (reps x).card ≤ B)
    (cover : ∀ x, ∀ y : G, ∃ g ∈ reps x, g⁻¹ * y ∈ image x) :
    (Set.range image).Finite ∧
    Nat.card (Set.range image) ≤ ∑ j : Fin B, (j.val.succ.factorial)^r :=
  M12.specialisation_range s hd image ho
    (fun x => (index_of_cover (image x) (reps x) (cover x)).1) B
    (fun x => (index_of_cover (image x) (reps x) (cover x)).2.trans (size x))

end Q473Plus.Audit.P01
