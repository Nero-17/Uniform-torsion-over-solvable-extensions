import Mathlib

namespace Q473Plus.Cad

theorem avoid_finite_subspaces2970
    {K V ι : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V]
    (S : Finset ι) (W : ι → Submodule K V)
    (proper : ∀ i ∈ S, ∃ x : V, x ∉ W i) :
    ∃ x : V, ∀ i ∈ S, x ∉ W i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨x, hx⟩ := ih (fun j hj =>
      proper j (Finset.mem_insert_of_mem hj))
    obtain ⟨y, hy⟩ := proper i (Finset.mem_insert_self _ _)
    have outside : ∀ j ∈ insert i S, x ∉ W j ∨ y ∉ W j := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inr hy
      · exact Or.inl (hx j hj)
    have unique : ∀ j ∈ insert i S, ∀ a b : K,
        x + a • y ∈ W j → x + b • y ∈ W j → a = b := by
      intro j hj a b ha hb
      by_contra hab
      have hsub : (a - b) • y ∈ W j := by
        rw [sub_smul]
        simpa only [add_sub_add_left_eq_sub] using (W j).sub_mem ha hb
      have hY : y ∈ W j := by
        simpa only [inv_smul_smul₀ (sub_ne_zero.mpr hab)] using
          (W j).smul_mem (a - b)⁻¹ hsub
      have hX : x ∈ W j := by
        simpa using (W j).sub_mem ha ((W j).smul_mem a hY)
      exact (outside j hj).elim (fun h => h hX) (fun h => h hY)
    let bad : ι → K := fun j =>
      if h : ∃ t : K, x + t • y ∈ W j then h.choose else 0
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((insert i S).image bad)
    refine ⟨x + t • y, ?_⟩
    intro j hj h
    have hex : ∃ a : K, x + a • y ∈ W j := ⟨t, h⟩
    have hbad : x + bad j • y ∈ W j := by
      unfold bad
      rw [dif_pos hex]
      exact hex.choose_spec
    exact ht (Finset.mem_image.mpr ⟨j, hj, unique j hj _ _ hbad h⟩)

theorem exists_free_nonzero2970 (K L : Type*) [Field K] [Infinite K]
    [Field L] [Algebra K L] [FiniteDimensional K L] :
    ∃ α : L, α ≠ 0 ∧ ∀ σ : L ≃ₐ[K] L, σ α = α → σ = 1 := by
  classical
  let W : Option {σ : L ≃ₐ[K] L // σ ≠ 1} → Submodule K L
    | none => ⊥
    | some σ => (σ.val.toLinearEquiv.toLinearMap - LinearMap.id).ker
  have proper : ∀ i, ∃ x : L, x ∉ W i := by
    intro i
    cases i with
    | none => exact ⟨1, by simp [W]⟩
    | some σ =>
      by_contra h
      apply σ.property
      apply AlgEquiv.ext
      intro x
      have hx : x ∈ W (some σ) := by
        by_contra hn
        exact h ⟨x, hn⟩
      change σ.val x - x = 0 at hx
      exact sub_eq_zero.mp hx
  obtain ⟨α, hα⟩ := avoid_finite_subspaces2970 Finset.univ W
    (fun i _ => proper i)
  refine ⟨α, ?_, ?_⟩
  · intro h
    exact hα none (Finset.mem_univ _) (by simp [W, h])
  intro σ hσ
  by_contra hn
  apply hα (some ⟨σ, hn⟩) (Finset.mem_univ _)
  change σ α - α = 0
  exact sub_eq_zero.mpr hσ

end Q473Plus.Cad
