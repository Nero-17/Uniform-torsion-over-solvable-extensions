import Mathlib

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem realCosetAction25 (H : Subgroup G) (ho : IsOpen (H : Set G))
    {n : ℕ} (e : (G ⧸ H) ≃ Fin n) :
    ∃ ρ : G →* Equiv.Perm (Fin n),
      (∀ i j, IsOpen {g : G | ρ g i = j}) ∧
      ∀ g : G, ρ g (e (QuotientGroup.mk (1 : G))) =
        e (QuotientGroup.mk (1 : G)) ↔ g ∈ H := by
  let ρ : G →* Equiv.Perm (Fin n) :=
    { toFun := fun g => (e.symm.trans (MulAction.toPerm g)).trans e
      map_one' := by ext i; simp
      map_mul' := by intro g h; ext i; simp [mul_smul] }
  have act (g : G) (x : G ⧸ H) : ρ g (e x) = e (g • x) := by
    change e (g • e.symm (e x)) = _
    rw [e.symm_apply_apply]
  refine ⟨ρ, ?_, ?_⟩
  · intro i j
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨y, rfl⟩ := e.surjective j
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        have eq : {g : G | ρ g (e (QuotientGroup.mk a)) = e (QuotientGroup.mk b)} =
            (fun g : G => b⁻¹ * (g * a)) ⁻¹' (H : Set G) := by
          ext g
          simp only [Set.mem_setOf_eq, act, e.injective.eq_iff, Set.mem_preimage]
          change (QuotientGroup.mk (g * a) : G ⧸ H) = QuotientGroup.mk b ↔ _
          rw [eq_comm, QuotientGroup.eq]
          rfl
        rw [eq]
        exact ho.preimage (continuous_const.mul (continuous_id.mul continuous_const))
  · intro g
    rw [act, e.injective.eq_iff]
    change (QuotientGroup.mk (g * 1) : G ⧸ H) = QuotientGroup.mk (1 : G) ↔ _
    rw [eq_comm, QuotientGroup.eq]
    simp

theorem realBoundedRepresentatives25 [CompactSpace G] (b : ℕ)
    (actions : ∀ n ≤ b, {ρ : G →* Equiv.Perm (Fin n) |
      ∀ i j, IsOpen {g : G | ρ g i = j}}.Finite) :
    {H : Subgroup G | IsOpen (H : Set G) ∧ Nat.card (G ⧸ H) ≤ b}.Finite := by
  classical
  let fix (n : ℕ) (ρ : G →* Equiv.Perm (Fin n)) (i : Fin n) : Set G :=
    {g | ρ g i = i}
  have pool : (⋃ n ∈ Set.Iic b, ⋃ ρ ∈ {ρ : G →* Equiv.Perm (Fin n) |
      ∀ i j, IsOpen {g : G | ρ g i = j}}, Set.range (fix n ρ)).Finite :=
    (Set.finite_Iic b).biUnion fun n hn =>
      (actions n hn).biUnion fun ρ _ => Set.finite_range _
  apply (pool.preimage (f := fun H : Subgroup G => (H : Set G))
    (show Function.Injective (fun H : Subgroup G => (H : Set G)) from
      fun _ _ h => SetLike.coe_injective h).injOn).subset
  rintro H ⟨ho,hb⟩
  letI : Finite (G ⧸ H) := Subgroup.quotient_finite_of_isOpen _ ho
  letI := Fintype.ofFinite (G ⧸ H)
  let e : (G ⧸ H) ≃ Fin (Nat.card (G ⧸ H)) :=
    Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  obtain ⟨ρ, hopen, hfix⟩ := realCosetAction25 H ho e
  exact Set.mem_iUnion₂.mpr ⟨_, hb, Set.mem_iUnion₂.mpr
    ⟨ρ, hopen, ⟨e (QuotientGroup.mk (1 : G)), Set.ext hfix⟩⟩⟩

end Q473Plus.Cad
