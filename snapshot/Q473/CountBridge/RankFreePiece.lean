import Q473.CountBridge.SplitRank
import Q473.CountBridge.Splitting

open AlgebraicGeometry CategoryTheory

namespace Q473.CountBridge

universe u
variable {k : Type u} [Field k]

/-- Geometric data for a piece before any dimension bound is chosen. -/
structure RankFreePiece (P : Problem k) where
  A : Scheme.{u}
  B : Scheme.{u}
  X : Scheme.{u}
  affine : IsAffine A
  π : B ⟶ A
  finite : AlgebraicGeometry.IsFinite π
  x : X ⟶ B
  j : X ⟶ P.X
  a : A ⟶ P.B
  sourceImm : IsPreimmersion j
  baseImm : IsPreimmersion a
  liftsOver : j ≫ P.x = x ≫ π ≫ a
  sourceRange : Set.range j ⊆ P.locus
  baseRange : Set.range a ⊆ P.parameters
  model : AlgebraicGeometry.IsFinite x ∨
    ∃ e : ℕ, 0 < e ∧ Smooth x ∧ SmoothOfRelativeDimension e x ∧
      GeometricallyIrreducible x ∧ IsAffine X ∧ Smooth (π ≫ a ≫ P.β) ∧
      IrreducibleSpace B

variable {P : Problem k} {r d : ℕ}

/-- The bound on the original fibers forces the strict rank inequality on
every positive-dimensional smooth piece. -/
def RankFreePiece.toPiece (C : RankFreePiece P) (hr : P.rankBelow r d) : Piece P r where
  A := C.A
  B := C.B
  X := C.X
  affine := C.affine
  π := C.π
  finite := C.finite
  x := C.x
  j := C.j
  a := C.a
  sourceImm := C.sourceImm
  baseImm := C.baseImm
  liftsOver := C.liftsOver
  sourceRange := C.sourceRange
  baseRange := C.baseRange
  model := by
    rcases C.model with hf | ⟨e, he, hsm, hs, hg, hx, hβ, hi⟩
    · exact .inl hf
    have := C.sourceImm
    refine .inr ⟨e, he, ?_, hsm, hs, hg, hx, hβ, hi⟩
    refine piece_fiber_rank hr C.x C.j (C.π ≫ C.a) C.liftsOver C.sourceRange ?_ e
    rintro _ ⟨t, rfl⟩
    exact C.baseRange ⟨C.π t, rfl⟩

@[simp] theorem RankFreePiece.toPiece_a (C : RankFreePiece P) (hr : P.rankBelow r d) :
    (C.toPiece hr).a = C.a := rfl

@[simp] theorem RankFreePiece.toPiece_j (C : RankFreePiece P) (hr : P.rankBelow r d) :
    (C.toPiece hr).j = C.j := rfl

end Q473.CountBridge
