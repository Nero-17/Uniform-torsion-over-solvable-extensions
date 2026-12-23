import Mathlib

namespace Q473.OrderSpan

open Matrix

variable {O K : Type*} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] {n : ℕ} (B : Subalgebra O (Matrix (Fin n) (Fin n) K))

noncomputable def columnMap (j : Fin n) : B →ₗ[O] (Fin n → K) where
  toFun A := (A : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single j 1
  map_add' A C := Matrix.add_mulVec _ _ _
  map_smul' r A := Matrix.smul_mulVec _ _ _

noncomputable def lattice : Submodule O (Fin n → K) :=
  Submodule.span O {v | ∃ j : Fin n, ∃ A : B, columnMap B j A = v}

theorem lattice_properties [Module.Finite O B] :
    (lattice B).FG ∧ Submodule.span K (lattice B : Set (Fin n → K)) = ⊤ ∧
    ∀ A ∈ B, ∀ v ∈ lattice B, A *ᵥ v ∈ lattice B := by
  have gen (j : Fin n) (A : B) : columnMap B j A ∈ lattice B :=
    Submodule.subset_span ⟨j, A, rfl⟩
  have eq : lattice B = ⨆ j, (columnMap B j).range := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨j, A, rfl⟩
      exact (le_iSup (fun i => (columnMap B i).range) j) ⟨A, rfl⟩
    · refine iSup_le fun j => ?_
      rintro _ ⟨A, rfl⟩
      exact gen j A
  refine ⟨eq.symm ▸ (Submodule.fg_iSup (fun j => (columnMap B j).range)
    (fun j => Submodule.fg_range _)), top_unique ?_, ?_⟩
  · rw [← (Pi.basisFun K (Fin n)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply Submodule.subset_span
    rw [Pi.basisFun_apply]
    change Pi.single j (1 : K) ∈ lattice B
    have h := gen j 1
    change (1 : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single j 1 ∈ lattice B at h
    rwa [Matrix.one_mulVec] at h
  · intro A hA
    change lattice B ≤ (lattice B).comap (A.mulVecLin.restrictScalars O)
    apply Submodule.span_le.mpr
    rintro _ ⟨j, C, rfl⟩
    change A *ᵥ ((C : Matrix (Fin n) (Fin n) K) *ᵥ Pi.single j 1) ∈ lattice B
    rw [Matrix.mulVec_mulVec]
    exact gen j (⟨A, hA⟩ * C)

end Q473.OrderSpan
