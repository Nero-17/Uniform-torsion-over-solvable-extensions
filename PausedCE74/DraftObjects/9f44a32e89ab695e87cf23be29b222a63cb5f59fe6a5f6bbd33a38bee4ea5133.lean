import L12

namespace Q473Plus.Audit.M12

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem specialisation_range {r : ℕ} (s : Fin r → G)
    (hd : Dense (Subgroup.closure (Set.range s) : Set G))
    {P : Type*} (image : P → Subgroup G)
    (ho : ∀ x, IsOpen (image x : Set G))
    (hf : ∀ x, (image x).FiniteIndex)
    (B : ℕ) (hb : ∀ x, (image x).index ≤ B) :
    (Set.range image).Finite ∧
    Nat.card (Set.range image) ≤ ∑ j : Fin B, (j.val.succ.factorial)^r := by
  classical
  let S := {H : Subgroup G | IsOpen (H : Set G) ∧ 0 < H.index ∧ H.index ≤ B}
  have sub : Set.range image ⊆ S := by
    rintro _ ⟨x, rfl⟩
    letI : (image x).FiniteIndex := hf x
    exact ⟨ho x, Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finiteIndex (image x)), hb x⟩
  have h : S.Finite ∧ Nat.card S ≤ ∑ j : Fin B, (j.val.succ.factorial)^r :=
    L12.bounded_sum s hd B
  letI : Finite S := h.1.to_subtype
  refine ⟨h.1.subset sub, le_trans ?_ h.2⟩
  exact Nat.card_le_card_of_injective (Set.inclusion sub) (Set.inclusion_injective sub)

end Q473Plus.Audit.M12
