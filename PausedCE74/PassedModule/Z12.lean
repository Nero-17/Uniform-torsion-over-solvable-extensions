import Y12

namespace Q473Plus.Audit.Z12

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem finite_on_open {X : Type*} [TopologicalSpace X]
    (η : X) (hη : Dense ({η} : Set X))
    [Countable {Z : Set X // IsClosed Z ∧ Z ≠ Set.univ}]
    {r : ℕ} (s : Fin r → Γ)
    (hd : Dense (Subgroup.closure (Set.range s) : Set Γ))
    {P : Type*} (point : P → X) (D : P → Type*) [∀ i, Group (D i)]
    (specialise : ∀ i, D i →* G)
    (f : P → Γ →* G) (hf : ∀ i, Continuous (f i))
    (exclude : ∀ x : ℕ → P,
      (∀ Z : Set X, IsClosed Z → Z ≠ Set.univ → ∃ j : ℕ, ∀ n ≥ j, point (x n) ∉ Z) →
      (∀ b, ∀ n ≥ b, IsOpen ((specialise (x n)).range : Set G) →
        b < (specialise (x n)).range.index) → False) :
    ∃ U : Set X, IsOpen U ∧ Dense U ∧ ∃ B : ℕ,
      (∀ i, point i ∈ U → IsOpen ((specialise i).range : Set G) ∧
        (specialise i).range.index ≤ B) ∧
      (Set.range (fun i : {i : P // point i ∈ U} =>
        (specialise i.val).range.comap (f i.val))).Finite := by
  classical
  letI : Nonempty {Z : Set X // IsClosed Z ∧ Z ≠ Set.univ} :=
    ⟨⟨∅, isClosed_empty, fun h => Set.notMem_empty η (h.symm ▸ Set.mem_univ η)⟩⟩
  obtain ⟨Z, hZ⟩ := exists_surjective_nat {Z : Set X // IsClosed Z ∧ Z ≠ Set.univ}
  obtain ⟨B, bound, fin⟩ := Y12.finite_off_initial_union s hd D specialise f hf
    (fun j => point ⁻¹' (Z j).val) (by
      intro x avoid grow
      apply exclude x _ grow
      intro W hw hp
      obtain ⟨j, hj⟩ := hZ ⟨W, hw, hp⟩
      refine ⟨j, fun n hn => ?_⟩
      have h : point (x n) ∉ (Z j).val := avoid j n hn
      rw [hj] at h
      exact h)
  let U : ℕ → Set X := fun b => {x | ∀ j ≤ b, x ∉ (Z j).val}
  have op : ∀ b, IsOpen (U b) := by
    intro b
    induction b with
    | zero =>
      have e : U 0 = (Z 0).valᶜ := by ext x; simp [U]
      rw [e]
      exact (Z 0).property.1.isOpen_compl
    | succ b ih =>
      have e : U (b+1) = U b ∩ (Z (b+1)).valᶜ := by
        ext x
        constructor
        · intro h
          exact ⟨fun j hj => h j (Nat.le.step hj), h _ le_rfl⟩
        · rintro ⟨h, hn⟩ j hj
          rcases Nat.eq_or_lt_of_le hj with rfl | lt
          · exact hn
          · exact h j (Nat.le_of_lt_succ lt)
      rw [e]
      exact ih.inter (Z (b+1)).property.1.isOpen_compl
  refine ⟨U B, op B, hη.mono ?_, B, bound, fin⟩
  apply Set.singleton_subset_iff.mpr
  intro j _ hj
  apply (Z j).property.2
  exact Set.eq_univ_of_forall fun x =>
    closure_minimal (Set.singleton_subset_iff.mpr hj) (Z j).property.1 (hη x)

end Q473Plus.Audit.Z12
