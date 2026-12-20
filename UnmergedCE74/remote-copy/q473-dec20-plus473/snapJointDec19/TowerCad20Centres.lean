import Mathlib

namespace Q473Plus.Cad

theorem cad_normalizing_coordinate
    {F ι : Type*} [Field F] [Finite ι]
    (O : ValuationSubring F) (x : ι → F) (hx : x ≠ 0) :
    ∃ b : ι, x b ≠ 0 ∧ ∀ i : ι, x i / x b ∈ O := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨a, ha⟩ : ∃ a : ι, x a ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have aux : ∀ s : Finset ι, ∃ b : ι, x b ≠ 0 ∧
      ∀ i ∈ s, x i / x b ∈ O := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨a, ha, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨b, hb, hs⟩ := ih
      by_cases hi : x i / x b ∈ O
      · refine ⟨b, hb, ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hks
        · exact hi
        · exact hs k hks
      · have hi0 : x i ≠ 0 := by
          intro h
          apply hi
          rw [h, zero_div]
          exact O.zero_mem
        have hbi : x b / x i ∈ O := by
          rw [← inv_div]
          exact (O.mem_or_inv_mem (x i / x b)).resolve_left hi
        refine ⟨i, hi0, ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hks
        · rw [div_self hi0]
          exact O.one_mem
        · have he : x k / x i = (x k / x b) * (x b / x i) := by
            field_simp
          rw [he]
          exact O.toSubring.mul_mem (hs k hks) hbi
  obtain ⟨b, hb, h⟩ := aux Finset.univ
  exact ⟨b, hb, fun i => h i (Finset.mem_univ i)⟩

theorem cad_span_range_sum {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (E : ι → M) (s : M) (hs : s ∈ Submodule.span R (Set.range E)) :
    ∃ t : ℕ, ∃ c : Fin t → R, ∃ z : Fin t → ι, s = ∑ i, c i • E (z i) := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact ⟨1, fun _ => 1, fun _ => j, by simp⟩
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, c, z, rfl⟩ := hx
    obtain ⟨n, d, w, rfl⟩ := hy
    refine ⟨m + n, Fin.append c d, Fin.append z w, ?_⟩
    rw [Fin.sum_univ_add]
    simp
  | smul a x _ hx =>
    obtain ⟨m, c, z, rfl⟩ := hx
    refine ⟨m, fun i => a * c i, z, ?_⟩
    simp only [Finset.smul_sum, mul_smul]

end Q473Plus.Cad
