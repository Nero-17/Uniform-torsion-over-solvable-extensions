import M12

namespace Q473Plus.Audit.N12

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem open_finite_index (H : Subgroup G) (ho : IsOpen (H : Set G)) :
    H.FiniteIndex := by
  classical
  let U : G → Set G := fun g => {x | g⁻¹ * x ∈ H}
  have op : ∀ g, IsOpen (U g) := fun g =>
    ho.preimage (continuous_const.mul continuous_id)
  have cov : Set.univ ⊆ ⋃ g, U g := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, show x⁻¹ * x ∈ H by simp⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U op cov
  have surj : Function.Surjective (fun g : ↥t => (QuotientGroup.mk g.val : G ⧸ H)) := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨g, hg, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact ⟨⟨g, hg⟩, QuotientGroup.eq.mpr hx⟩
  letI : Finite (G ⧸ H) := Finite.of_surjective _ surj
  exact ⟨show Nat.card (G ⧸ H) ≠ 0 from Nat.card_pos.ne'⟩

theorem compact_specialisation_range {r : ℕ} (s : Fin r → G)
    (hd : Dense (Subgroup.closure (Set.range s) : Set G))
    {P : Type*} (image : P → Subgroup G)
    (ho : ∀ x, IsOpen (image x : Set G))
    (B : ℕ) (hb : ∀ x, (image x).index ≤ B) :
    (Set.range image).Finite ∧
    Nat.card (Set.range image) ≤ ∑ j : Fin B, (j.val.succ.factorial)^r :=
  M12.specialisation_range s hd image ho
    (fun x => open_finite_index (image x) (ho x)) B hb

end Q473Plus.Audit.N12
