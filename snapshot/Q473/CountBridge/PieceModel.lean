import Q473.CountBridge.Splitting
import Q473.CountBridge.Immersed
import Q473.CountBridge.PowerDimension
import Q473.CountBridge.DenseGeometric
import Q473.CountBridge.BaseRank

/-! # From geometric splitting to the induction hypotheses -/

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Q473.CountBridge

universe u
variable {k : Type u} [Field k] {good : VarietyProperty.{u}}
    {target : ∀ T Z : Scheme.{u}, (Z ⟶ T) → Prop} {P : Problem k}
    {r d : ℕ}

noncomputable def Piece.toBranch (C : Piece P r) (h : Controlled good P) (hr : P.rankBelow r d)
    (powers : FiberPowerInput k good target) :
    Branch (Controlled (k := k) good) target r d where
  A := C.A
  B := C.B
  X := C.X
  affine := C.affine
  π := C.π
  finite := C.finite
  x := C.x
  β := C.π ≫ C.a ≫ P.β
  model := by
    rcases C.model with hf | ⟨e, he, her, hsm, hs, hg, hx, hβ, hi⟩
    · exact .inl hf
    have := C.affine
    have := C.finite
    have := C.sourceImm
    have := C.baseImm
    have hB : IsAffine C.B := isAffine_of_isAffineHom C.π
    obtain ⟨m, hm, hd⟩ := piece_base_rank C.π C.a C.baseRange hr.2
    let β := C.π ≫ C.a ≫ P.β
    have hsmβ : Smooth β := hβ
    have hqc : QuasiCompact C.x := by infer_instance
    have hqcβ : QuasiCompact β := by infer_instance
    have hf : (onParameters C.x β Set.univ).goodFibers good :=
      goodFibers_of_piece h.fibers C.j (C.π ≫ C.a) C.liftsOver C.sourceRange (by
        rintro _ ⟨t,rfl⟩
        exact C.baseRange ⟨C.π t,rfl⟩)
    let F : SmoothStratum (Controlled (k := k) good) r d :=
      { X := C.X
        B := C.B
        x := C.x
        β := β
        smooth := hsm
        irreducible := hi
        fiberRank := e
        baseRank := m
        hf := her
        hb := hm
        dimBase := hd
        dimFibers := dim_le_smoothFiber C.x e
        integralSlices := irreducible_forgetFiber C.x
        dimSlices := dim_le_forgetFiber C.x e
        finDim := exists_power_dimension_bound C.x β
        eligibleBase := fun _ hc _ => controlled_base C.x β hf hc
        eligibleSlice := fun n _ hc _ => controlled_slice C.x β hf n hc }
    right
    refine ⟨F, ?_, Iso.refl _, Iso.refl _, ?_, ?_⟩
    · intro dense
      exact powers C.X C.B C.x β hx hB hsmβ (geometric_of_dense β dense) e he hs hg hf
    · exact (Category.id_comp C.x).trans (Category.comp_id C.x).symm
    · exact Category.id_comp β

noncomputable def LocalPieces.toImmersed {V : Set P.parameters}
    (C : LocalPieces P r V) (h : Controlled good P) (hr : P.rankBelow r d)
    (powers : FiberPowerInput k good target) :
    ImmersedStrata (Controlled good) target P r d V where
  N := C.N
  pieces := fun i => (C.pieces i).toBranch h hr powers
  j := fun i => (C.pieces i).j
  a := fun i => (C.pieces i).a
  sourceImm := fun i => (C.pieces i).sourceImm
  baseImm := fun i => (C.pieces i).baseImm
  liftsOver := fun i => (C.pieces i).liftsOver
  ground := fun _ => rfl
  baseCover := C.baseCover
  cover := C.cover

theorem GeometricSplitting.stratifications (split : GeometricSplitting k)
    (powers : FiberPowerInput k good target) :
    HasStratifications (Controlled (k := k) good) target := by
  apply HasImmersedStrata.stratifications
  intro P h
  refine ⟨h.noetherian, ?_⟩
  intro r d hr Z hZ hi
  obtain ⟨U, ho, hne, ⟨C⟩⟩ := split P h.baseFt h.baseQc h.familyFt h.familyQc
    h.parameters h.locus r d hr Z hZ hi
  exact ⟨U, ho, hne, ⟨C.toImmersed h hr powers⟩⟩

end Q473.CountBridge
