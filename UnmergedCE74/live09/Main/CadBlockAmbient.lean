import CadStabilizerCompact

namespace Q473Plus.Cad.StalkAction

variable {G Γ ι : Type*} [Group G] [Group Γ] [MulAction G ι]
    [TopologicalSpace G] [CompactSpace G] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [T2Space Γ] [TopologicalSpace ι] [T1Space ι]

/-- A finite-index block projection suffices. The ambient index includes
the index of the projection image, even when the stabilizer is compact. -/
theorem ambient_block_bound (A : StalkAction G Γ ι)
    (ht : ‹TopologicalSpace G› = TopologicalSpace.induced A.configCoordinates inferInstance)
    (i : ι) (H : Subgroup G) (hc : IsClosed (H : Set G)) [H.FiniteIndex]
    [(A.onBlock i).range.FiniteIndex] :
    IsOpen (blockImage (MulAction.stabilizer G i) (A.onBlock i) H : Set Γ) ∧
    (blockImage (MulAction.stabilizer G i) (A.onBlock i) H).index ≤
      (H.comap (MulAction.stabilizer G i).subtype).index * (A.onBlock i).range.index := by
  letI := A.compact_stabilizer_of_coordinates ht i
  have closed : IsClosed (H.comap (MulAction.stabilizer G i).subtype :
      Set (MulAction.stabilizer G i)) := hc.preimage continuous_subtype_val
  have imageClosed : IsClosed (blockImage (MulAction.stabilizer G i) (A.onBlock i) H :
      Set Γ) := (closed.isCompact.image (A.continuous_block_of_coordinates ht i)).isClosed
  haveI := blockImage_finiteIndex (MulAction.stabilizer G i) (A.onBlock i) H
  have ne : (H.comap (MulAction.stabilizer G i).subtype).index ≠ 0 :=
    Subgroup.finiteIndex_iff.mp inferInstance
  have nr : (A.onBlock i).range.index ≠ 0 := Subgroup.finiteIndex_iff.mp inferInstance
  exact ⟨Subgroup.isOpen_of_isClosed_of_finiteIndex _ imageClosed,
    Nat.le_of_dvd (Nat.pos_of_ne_zero (mul_ne_zero ne nr))
      (blockImage_index_dvd (MulAction.stabilizer G i) (A.onBlock i) H)⟩

theorem full_block_specialization_bound {K L : Type*}
    [Field K] [Field L] [Algebra K L] (A : StalkAction G Γ ι)
    (ht : ‹TopologicalSpace G› = TopologicalSpace.induced A.configCoordinates inferInstance)
    (E : IntermediateField K L) (σ : (L ≃ₐ[K] L) →* G)
    (τ : (L ≃ₐ[E] L) →* Γ) (e : (E →ₐ[K] L) ≃ ι)
    (equivariance : ∀ g : L ≃ₐ[K] L, e (g.toAlgHom.comp E.val) = σ g • e E.val)
    (comparison : ∀ g : L ≃ₐ[E] L, A.act (σ (g.restrictScalars K)) (e E.val) = τ g)
    (closed : IsClosed (σ.range : Set G)) [σ.range.FiniteIndex]
    (sur : Function.Surjective (A.onBlock (e E.val))) :
    IsOpen (τ.range : Set Γ) ∧ τ.range.index ≤
      (σ.range.comap (MulAction.stabilizer G (e E.val)).subtype).index := by
  have top : (A.onBlock (e E.val)).range = ⊤ := MonoidHom.range_eq_top.mpr sur
  haveI : (A.onBlock (e E.val)).range.FiniteIndex := by
    rw [top]
    infer_instance
  have h := A.ambient_block_bound ht (e E.val) σ.range closed
  rw [A.specialization_image E σ τ e equivariance comparison, top,
    Subgroup.index_top, mul_one] at h
  exact h

end Q473Plus.Cad.StalkAction
