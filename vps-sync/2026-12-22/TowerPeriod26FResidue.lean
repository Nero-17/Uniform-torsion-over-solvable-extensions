import TowerCad20Arithmetic
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace Q473Plus.Cad

/-- The orbit of a chosen embedding over the residue field has at most
the absolute degree of the point.  Representatives work simultaneously
for the Galois group and every image of it. -/
theorem residueRestrictedImageCover
    {k K Ω G : Type*} [Field k] [Field K] [Field Ω] [Group G]
    [Algebra ℚ k] [Algebra ℚ K] [Algebra k K] [IsScalarTower ℚ k K]
    [Algebra k Ω] [FiniteDimensional ℚ k] [FiniteDimensional ℚ K]
    [FiniteDimensional k K] [CharZero k]
    (i : K →ₐ[k] Ω) (ρ : (Ω ≃ₐ[k] Ω) →* G)
    (d : ℕ) (hd : Module.finrank ℚ K ≤ d) :
    Module.finrank k K ≤ d ∧
    ∃ s : Finset (Ω ≃ₐ[k] Ω), s.card ≤ d ∧
      ∀ σ : Ω ≃ₐ[k] Ω, ∃ τ ∈ s, ∃ u : Ω ≃ₐ[k] Ω,
        (∀ x : K, u (i x) = i x) ∧ σ = τ * u ∧ ρ σ = ρ τ * ρ u := by
  classical
  have hdeg : Module.finrank k K ≤ d := by
    apply le_trans _ hd
    rw [← Module.finrank_mul_finrank ℚ k K]
    exact Nat.le_mul_of_pos_left _ (Module.finrank_pos (R := ℚ) (M := k))
  let orbit : (Ω ≃ₐ[k] Ω) → (K →ₐ[k] Ω) := fun σ => σ.toAlgHom.comp i
  letI := Fintype.ofFinite (Set.range orbit)
  let rep : Set.range orbit → (Ω ≃ₐ[k] Ω) := fun y => Classical.choose y.property
  refine ⟨hdeg, Finset.univ.image rep, ?_, ?_⟩
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ]
    refine (Fintype.card_le_of_injective (fun y : Set.range orbit => y.val)
      Subtype.val_injective).trans ?_
    let j := IsScalarTower.toAlgHom k Ω (AlgebraicClosure Ω)
    refine (Fintype.card_le_of_injective (fun f : K →ₐ[k] Ω => j.comp f) ?_).trans ?_
    · intro f g h
      exact AlgHom.ext fun x => j.injective (DFunLike.congr_fun h x)
    · rw [AlgHom.card k K (AlgebraicClosure Ω)]
      exact hdeg
  · intro σ
    let y : Set.range orbit := ⟨orbit σ, σ, rfl⟩
    have he : orbit (rep y) = orbit σ := Classical.choose_spec y.property
    refine ⟨rep y, Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩,
      (rep y)⁻¹ * σ, ?_, by simp, by simp⟩
    intro x
    have hx : rep y (i x) = σ (i x) := DFunLike.congr_fun he x
    change (rep y).symm (σ (i x)) = i x
    rw [← hx, AlgEquiv.symm_apply_apply]

end Q473Plus.Cad
