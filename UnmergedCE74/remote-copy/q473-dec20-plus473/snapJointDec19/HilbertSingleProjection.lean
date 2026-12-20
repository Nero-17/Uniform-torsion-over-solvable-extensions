import HilbertSingleNormalized
namespace Q473Plus.Effect.Payload.HilbertSingle
variable {L G : Type} [Field L] [Fintype G] [DecidableEq G] {n d : ℕ} (p : G ↪ Exp n d)

theorem chart_of_projection (S : Submodule L (Exp n d → L))
    (e : S ≃ₗ[L] (G → L)) (proj : ∀ x i, e x i = x.val (p i)) :
    ∃ z : Free p → L, LinearIndependent L (chartRow p (pad p z)) ∧
      Submodule.span L (Set.range (chartRow p (pad p z))) = S := by
  let a : G → Exp n d → L := fun i => (e.symm (Pi.single i 1)).val
  have unit (i j : G) : a i (p j) = if i = j then 1 else 0 := by
    unfold a
    rw [← proj, e.apply_symm_apply]
    simp [Pi.single_apply, eq_comm]
  obtain ⟨z,hz,_⟩ := normalized_chart p a unit
  refine ⟨z, chartRow_independent p _, ?_⟩
  rw [hz]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (e.symm (Pi.single i 1)).property
  · intro x hx
    let y : S := ⟨x,hx⟩
    have he : (∑ i, (e y i) • (Pi.single i 1 : G → L)) = e y := by
      funext j
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite]
    have hy : ∑ i, (e y i) • a i = x := by
      have h := congrArg (fun t => S.subtype (e.symm t)) he
      simpa only [map_sum, map_smul, LinearEquiv.symm_apply_apply, a, y,
        Submodule.subtype_apply] using h
    rw [← hy]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩))

#print axioms chart_of_projection
end Q473Plus.Effect.Payload.HilbertSingle
