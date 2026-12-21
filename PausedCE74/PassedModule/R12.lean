import Q12
import N12

namespace Q473Plus.Audit.R12

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

noncomputable def labels (H : Subgroup G) (ho : IsOpen (H : Set G)) :
    (G ⧸ H) ≃ Fin H.index := by
  classical
  letI : H.FiniteIndex := N12.open_finite_index H ho
  letI := Fintype.ofFinite (G ⧸ H)
  apply Fintype.equivFinOfCardEq
  exact (Nat.card_eq_fintype_card (α := G ⧸ H)).symm

theorem specialised_comaps {r : ℕ} (s : Fin r → Γ)
    (hd : Dense (Subgroup.closure (Set.range s) : Set Γ))
    {P : Type*} (D : P → Type*) [∀ i, Group (D i)]
    (specialise : ∀ i, D i →* G)
    (f : P → Γ →* G) (hf : ∀ i, Continuous (f i))
    (ho : ∀ i, IsOpen ((specialise i).range : Set G))
    (B : ℕ) (hb : ∀ i, (specialise i).range.index ≤ B) :
    (Set.range (fun i => (specialise i).range.comap (f i))).Finite ∧
    Nat.card (Set.range (fun i => (specialise i).range.comap (f i))) ≤
      ∑ j : Fin B, (j.val.succ.factorial)^r :=
  Q12.pullback_range s hd f hf (fun i => (specialise i).range) ho
    (fun i => (specialise i).range.index)
    (fun i => labels (specialise i).range (ho i)) B hb

end Q473Plus.Audit.R12
