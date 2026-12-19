import Q473.CountBridge.ClosedFibre
import Q473.CountBridge.GeomFibers
import Q473.CountBridge.RankNat

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473.Height TopologicalSpace

namespace Q473.CountBridge

universe u

variable {k : Type u} [Field k] {X B : Scheme.{u}} (x : X ⟶ B)

theorem isNoetherian_power [AlgebraicGeometry.IsNoetherian B] [IsProper x] (n : ℕ) :
    AlgebraicGeometry.IsNoetherian (power x n) := by
  induction n with
  | zero => exact ‹AlgebraicGeometry.IsNoetherian B›
  | succ n ih =>
    have : IsProper (forget x n) := by
      change IsProper (pullback.fst (base x n) x)
      infer_instance
    rw [AlgebraicGeometry.isNoetherian_iff]
    exact ⟨LocallyOfFiniteType.isLocallyNoetherian (forget x n),
      QuasiCompact.compactSpace_of_compactSpace (forget x n)⟩

/-- Over a Noetherian base, the proper-fibre estimate supplies all the
    slice bounds for a family with geometrically irreducible curve fibres. -/
theorem curve_slice_bounds [AlgebraicGeometry.IsNoetherian B] [IsProper x]
    [GeometricallyIrreducible x] (β : B ⟶ ptSpec k)
    (hdim : ∀ n (t : power x n),
      topologicalKrullDim {z : power x (n + 1) // forget x n z = t} = 1) :
    SliceBounds x β := by
  have : Subsingleton (ptSpec k) := ⟨fun _ _ =>
    (specOrderIsoPrimeSpectrum (CommRingCat.of k)).injective
      (Subsingleton.elim (α := PrimeSpectrum k) _ _)⟩
  apply sliceBounds_of_problems x β
  intro n Z hZ _
  have : AlgebraicGeometry.IsNoetherian (power x n) := isNoetherian_power x n
  have : AlgebraicGeometry.IsNoetherian (power x (n + 1)) := isNoetherian_power x (n + 1)
  have : IsProper (forget x n) := by
    change IsProper (pullback.fst (base x n) x)
    infer_instance
  have : NoetherianSpace (onSlice x β n Z).B :=
    inferInstanceAs (NoetherianSpace (power x n))
  have : NoetherianSpace (onSlice x β n Z).X :=
    inferInstanceAs (NoetherianSpace (power x (n + 1)))
  have : IsProper (onSlice x β n Z).x := inferInstanceAs (IsProper (forget x n))
  apply Problem.bounded_of_closed_dimension_zero _ hZ
  intro t ht
  have : IrreducibleSpace {z : power x (n + 1) // forget x n z = t} :=
    irreducible_forgetFiber x n t
  have hd : topologicalKrullDim {z : power x (n + 1) // forget x n z = t} =
      ((1 : ℕ) : WithBot ℕ∞) := by simpa using hdim n t
  exact dim_le_of_lt_succ (r := 0)
    ((dim_lt_fiber (p := forget x n) (x := t) hZ ht hd).trans_eq hd)

end Q473.CountBridge
