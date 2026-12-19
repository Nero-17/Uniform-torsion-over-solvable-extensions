import Q473.CountBridge.ProductType
import Q473.CountBridge.WeilEval
import Q473.CountBridge.ControlledWeil

/-! # The point-counting hypotheses for a geometric moduli space -/

open AlgebraicGeometry CategoryTheory

namespace Q473.CountBridge

variable {k : Type} [Field k] {Y : Scheme.{0}}

/-- The representability statement for the constant family over a finite
étale cover. It does not impose any arithmetic or hyperbolicity condition. -/
def WeilModels (y : Y ⟶ ptSpec k) : Prop :=
  ∀ (A B : Scheme.{0}) (π : A ⟶ B) (β : B ⟶ ptSpec k),
    IsAffine B → AlgebraicGeometry.IsFinite π → Etale π →
    ∃ (W : Scheme.{0}) (w : W ⟶ B),
      Nonempty (WeilRepresentation π β y w) ∧ LocallyOfFiniteType w ∧ QuasiCompact w

theorem goodFibers_of_weil [CharZero k]
    {y : Y ⟶ ptSpec k} [LocallyOfFiniteType y] [QuasiCompact y] [IsSeparated y]
    (hg : GeometricGeneralType y) (add : GeneralTypeAddition)
    {A B W : Scheme.{0}} {π : A ⟶ B} {β : B ⟶ ptSpec k} {w : W ⟶ B}
    [AlgebraicGeometry.IsFinite π] [Etale π] (e : WeilRepresentation π β y w) :
    (onParameters w β Set.univ).goodFibers generalTypeTest := by
  dsimp only [Problem.goodFibers, onParameters]
  intro L _ _ b _ T τ j hj _ hjoint
  obtain ⟨ι, hi, xs, hx, hm⟩ := weil_eval_finite_etale e b τ j hj hjoint
  exact hg.test add (b ≫ β) τ xs hx hm

theorem controlledModels_of_geometricGeneralType [CharZero k]
    {y : Y ⟶ ptSpec k} [LocallyOfFiniteType y] [QuasiCompact y] [IsSeparated y]
    (hg : GeometricGeneralType y) (add : GeneralTypeAddition)
    (models : WeilModels y) (D : ℕ) :
    HasControlledWeilModels y D generalTypeTest := by
  intro e he hd R A _ _ _ _ _ _ _ _ hr hf het
  obtain ⟨W, w, ⟨rep⟩, hft, hq⟩ :=
    models _ _ (Spec.algebraMap R A) (Spec.algebraMap k R) inferInstance hf het
  exact ⟨W, w, ⟨rep⟩, hft, hq, goodFibers_of_weil hg add rep⟩

end Q473.CountBridge
