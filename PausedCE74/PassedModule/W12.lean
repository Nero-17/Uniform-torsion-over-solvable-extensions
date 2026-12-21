import R12
import T12

namespace Q473Plus.Audit.W12

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem frame_specialised_comaps {r g : ℕ} (s : Fin r → Γ)
    (hd : Dense (Subgroup.closure (Set.range s) : Set Γ))
    {P : Type*} (D : P → Type*) [∀ i, Group (D i)]
    (specialise : ∀ i, D i →* G)
    (f : P → Γ →* G) (hf : ∀ i, Continuous (f i))
    (ho : ∀ i, IsOpen ((specialise i).range : Set G))
    (W : P → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module (ZMod 3) (W i)]
    (ρ : ∀ i, G →* (W i ≃ₗ[ZMod 3] W i))
    (α : ∀ i, (Fin (2*g) → ZMod 3) ≃ₗ[ZMod 3] W i)
    (lift : ∀ i, (ρ i).ker ≤ (specialise i).range) :
    (Set.range (fun i => (specialise i).range.comap (f i))).Finite ∧
    Nat.card (Set.range (fun i => (specialise i).range.comap (f i))) ≤
      ∑ j : Fin (Nat.card ((Fin (2*g) → ZMod 3) ≃ₗ[ZMod 3] (Fin (2*g) → ZMod 3))),
        (j.val.succ.factorial)^r := by
  refine R12.specialised_comaps s hd D specialise f hf ho _ ?_
  intro i
  obtain ⟨hfin, bound⟩ := T12.frame_kernel_bound (ρ i) (α i)
  letI : (ρ i).ker.FiniteIndex := hfin
  classical
  letI := Fintype.ofFinite (G ⧸ (ρ i).ker)
  let t := Finset.univ.image (fun q : G ⧸ (ρ i).ker => q.out)
  have cover : ∀ x : G, ∃ y ∈ t, y⁻¹ * x ∈ (specialise i).range := by
    intro x
    let q : G ⧸ (ρ i).ker := QuotientGroup.mk x
    refine ⟨q.out, Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩, lift i ?_⟩
    exact QuotientGroup.eq.mp (Quotient.out_eq q)
  refine (P01.index_of_cover (specialise i).range t cover).2.trans (le_trans ?_ bound)
  change t.card ≤ Nat.card (G ⧸ (ρ i).ker)
  rw [Nat.card_eq_fintype_card]
  exact Finset.card_image_le.trans (by simp)

end Q473Plus.Audit.W12

