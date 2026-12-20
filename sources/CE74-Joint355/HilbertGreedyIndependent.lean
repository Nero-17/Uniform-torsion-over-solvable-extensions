import Mathlib

namespace Q473Plus.Effect.Payload.HilbertBoundedCode

theorem greedy_independent {L V : Type} [Field L] [AddCommGroup V] [Module L V]
    {d : ℕ} (v : Fin d → V) (s : Finset (Fin d))
    (h : ∀ i ∈ s, v i ∉ Submodule.span L (v '' Set.Iio i)) :
    LinearIndependent L (fun i : ↥s => v i.val) := by
  classical
  rw [linearIndependent_iff']
  intro t c rel j hj
  by_contra hn
  let u := t.filter (fun i => c i ≠ 0)
  have hu : u.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hn⟩⟩
  let k := u.max' hu
  have hk : k ∈ u := Finset.max'_mem u hu
  obtain ⟨hkt, hck⟩ := Finset.mem_filter.mp hk
  let U := Submodule.span L (v '' Set.Iio k.val)
  have rest : ∑ i ∈ t.erase k, c i • v i.val ∈ U := by
    apply Submodule.sum_mem
    intro i hi
    obtain ⟨hne, hit⟩ := Finset.mem_erase.mp hi
    by_cases hz : c i = 0
    · simp [hz]
    have hik : i < k := lt_of_le_of_ne
      (Finset.le_max' u i (Finset.mem_filter.mpr ⟨hit, hz⟩)) hne
    exact U.smul_mem _ (Submodule.subset_span ⟨i.val, hik, rfl⟩)
  have eq : (∑ i ∈ t.erase k, c i • v i.val) + c k • v k.val = 0 :=
    (Finset.sum_erase_add t (fun i => c i • v i.val) hkt).trans rel
  have term : c k • v k.val ∈ U := by
    rw [show c k • v k.val = -(∑ i ∈ t.erase k, c i • v i.val) from
      eq_neg_of_add_eq_zero_left ((add_comm _ _).trans eq)]
    exact U.neg_mem rest
  apply h k.val k.property
  simpa [smul_smul, hck] using U.smul_mem (c k)⁻¹ term

end Q473Plus.Effect.Payload.HilbertBoundedCode
