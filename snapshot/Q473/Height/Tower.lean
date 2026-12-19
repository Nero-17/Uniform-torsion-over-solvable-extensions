import Q473.Height.Transfer
import Q473.Height.Dominance
import Q473.Height.Induction

/-!
# A fiber-power descent step supplied by the height argument

The source can first undergo a base change. The required lifting property
is restricted to rational tuples. The two smaller-family reductions are
separate inputs, covering the proper closed base and the proper slices.
-/

namespace Q473.Height

open Module

universe u

theorem CountFamily.Reduction.tower_of_relative
    {lower : CountFamily.{u} → Prop}
    {Y : ℕ → Type u} [∀ n, TopologicalSpace (Y n)] (T : SliceTower.{u,u} Y)
    (hopen : ∀ n, IsOpenMap (T.forget n))
    (baseStep : ∀ Z : Set (Y 0), IsClosed Z → (∃ b, b ∉ Z) →
      CountFamily.Reduction lower (CountFamily.onBase T Z))
    (fiberStep : ∀ n (Z : Set (Y (n + 1))), IsClosed Z → (∃ y, y ∉ Z) →
      CountFamily.Reduction lower (CountFamily.slices T n Z))
    {P F k V A I D : Type} [Field F] [CharZero F] [Countable F] [Field k] [NumberField k]
    [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A] [Finite D]
    (atlas : Atlas P F k V A I D)
    {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] [Nontrivial X]
    (point : P → X) (closedPoint : ∀ p, IsClosed ({point p} : Set X))
    (northcott : ∀ B : ℝ, {p | atlas.height p ≤ B}.Finite)
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (facts : atlas.LocalFacts (fun p => point p ∈ U))
    (basis : Basis I F Ω[F⁄ℚ])
    (determinant : ∀ a, atlas.jac a = basis.det
      (fun j => (atlas.unitFn a j)⁻¹ • KaehlerDifferential.D ℚ F (atlas.unitFn a j)))
    (external : atlas.RelativeInput)
    (badLocus : F → Set X) (closed : ∀ x, IsClosed (badLocus x))
    (proper : ∀ x, badLocus x ≠ Set.univ)
    (regular : RegularEval (fun x p => point p ∉ badLocus x) atlas.eval)
    (presentations : ∀ x, HomogeneousHeightData atlas.weight atlas.projectiveLog
      (fun p => atlas.scalarHeight (atlas.eval x p)) (fun p => point p ∉ badLocus x))
    (n : ℕ) {Z : Type*} [TopologicalSpace Z] (π : Z → Y n) (hπ : IsOpenMap π)
    (lifted : Set Z) (lifts : ∀ x ∈ T.rational n, ∃ z ∈ lifted, π z = x)
    (single : ∀ x ∈ T.rational n, (π ⁻¹' {x}).Subsingleton)
    (f : Z → X) {W : Set Z} (hW : IsOpen W) (hf : ContinuousOn f W)
    (dominant : Dense (f '' W)) (maps : Set.MapsTo f (lifted ∩ W) (Set.range point)) :
    CountFamily.Reduction lower (CountFamily.onBase T Set.univ) := by
  have target : ¬ Dense (Set.range point) :=
    atlas.not_dense_of_relative point closedPoint northcott hU hne facts basis determinant
      external badLocus closed proper regular presentations
  refine CountFamily.Reduction.tower T hopen ⟨n, ?_⟩ baseStep fiberStep
  intro hdense
  exact not_dense_of_dominant_on_open hW hf dominant maps target
    (dense_of_singleton_fibers hπ hdense lifts single)

end Q473.Height
