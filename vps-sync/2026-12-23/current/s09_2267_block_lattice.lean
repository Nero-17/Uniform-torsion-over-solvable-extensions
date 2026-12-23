import s09_2267_order_span

namespace Q473.BlockLattice2267
open Matrix
noncomputable section

variable {n : ℕ} (d : Fin n → ℕ)
abbrev Blocks (R : Type*) := ∀ i, Matrix (Fin (d i)) (Fin (d i)) R

variable (V F : Type*) [CommRing V] [IsDomain V] [ValuationRing V]
    [Field F] [Algebra V F] [IsFractionRing V F]

def extendBlocks : Blocks d V →ₐ[V] Blocks d F :=
  AlgHom.pi fun i => ((Algebra.ofId V F).mapMatrix).comp
    (Pi.evalAlgHom V (fun j => Matrix (Fin (d j)) (Fin (d j)) V) i)

theorem extend_unit (i : Fin n) (a b : Fin (d i)) :
    extendBlocks d V F (Pi.single i (Matrix.single a b (1 : V))) =
      (Pi.single i (Matrix.single a b (1 : F)) : Blocks d F) := by
  funext j
  change ((Pi.single i (Matrix.single a b (1 : V)) : Blocks d V) j).map
    (Algebra.ofId V F) = _
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same, Pi.single_eq_same, Matrix.map_single, map_one]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
    ext r s
    simp

variable {F} {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Blocks d F →ₐ[F] Matrix I I F)

def action : Blocks d V →ₐ[V] Matrix I I F :=
  (ρ.restrictScalars V).comp (extendBlocks d V F)

def col (j : I) : Blocks d V →ₗ[V] (I → F) where
  toFun B := action d V ρ B *ᵥ Pi.single j 1
  map_add' B C := by rw [map_add, Matrix.add_mulVec]
  map_smul' r B := by
    change action d V ρ (r • B) *ᵥ Pi.single j 1 =
      r • (action d V ρ B *ᵥ Pi.single j 1)
    rw [map_smul, Matrix.smul_mulVec]

def Z : Submodule V (I → F) :=
  Submodule.span V {v | ∃ (B : Blocks d V) (j : I),
    ρ (fun i => (B i).map (algebraMap V F)) *ᵥ Pi.single j 1 = v}

theorem properties :
    (Z d V ρ).FG ∧ (∀ j : I, Pi.single j (1 : F) ∈ Z d V ρ) ∧
    (∀ B : Blocks d V, ∀ v ∈ Z d V ρ,
      ρ (fun i => (B i).map (algebraMap V F)) *ᵥ v ∈ Z d V ρ) ∧
    (∀ i : Fin n, ∀ a b : Fin (d i), ∀ v ∈ Z d V ρ,
      ρ (Pi.single i (Matrix.single a b 1)) *ᵥ v ∈ Z d V ρ) := by
  have gen (B : Blocks d V) (j : I) : col d V ρ j B ∈ Z d V ρ :=
    Submodule.subset_span ⟨B,j,rfl⟩
  have eq : Z d V ρ = ⨆ j, (col d V ρ j).range := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨B,j,rfl⟩
      exact (le_iSup (fun i => (col d V ρ i).range) j) ⟨B,rfl⟩
    · refine iSup_le fun j => ?_
      rintro _ ⟨B,rfl⟩
      exact gen B j
  have stable (B : Blocks d V) : ∀ v ∈ Z d V ρ, action d V ρ B *ᵥ v ∈ Z d V ρ := by
    change Z d V ρ ≤ (Z d V ρ).comap ((action d V ρ B).mulVecLin.restrictScalars V)
    apply Submodule.span_le.mpr
    rintro _ ⟨C,j,rfl⟩
    change action d V ρ B *ᵥ (action d V ρ C *ᵥ Pi.single j 1) ∈ Z d V ρ
    rw [Matrix.mulVec_mulVec, ← map_mul]
    exact gen (B * C) j
  refine ⟨?_, ?_, stable, ?_⟩
  · rw [eq]
    exact Submodule.fg_iSup (fun j => (col d V ρ j).range) (fun j => Submodule.fg_range _)
  · intro j
    have h := gen 1 j
    change action d V ρ 1 *ᵥ Pi.single j 1 ∈ Z d V ρ at h
    rwa [map_one, Matrix.one_mulVec] at h
  · intro i a b v hv
    rw [← extend_unit d V F i a b]
    exact stable (Pi.single i (Matrix.single a b (1 : V))) v hv

end
end Q473.BlockLattice2267
