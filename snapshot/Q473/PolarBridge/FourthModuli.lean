import Q473.PolarBridge.NaturalFrameIso
import Q473.PolarBridge.RationalMark
import Q473.PolarBridge.TorusLevel
import Q473.PolarBridge.PositiveUnit

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge Q473.CountBridge AlgebraicGeometry CategoryTheory
variable {K : Type} [Field K] [NumberField K] {B : AbelianVariety K}
  {Z : PolarizedSources B} {F : IntermediateField K (AlgebraicClosure K)} {u : ℕ}
  {k : Type} [Field k] [NumberField k] {Y : Scheme.{0}} {y : Y ⟶ ptSpec k}

/-- The standard symplectic module of the fourth power has four copies
of the one-factor symplectic basis. -/
def standardFour (m u : ℕ) :=
  sumPairing (sumPairing (symplecticForm m (ZMod (3 ^ u))))

/-- Precisely the self-adjoint positive automorphisms occurring in
the Riemann form criterion for a principal polarization. -/
abbrev PositiveAutomorphism {R : Type} [Ring R] [StarRing R] {N : ℕ}
    (ρ : R →+* Matrix (Fin N) (Fin N) ℝ) :=
  {H : FourMatrix R // star H = H ∧ IsUnit H ∧
    (Q473.Polar.blockRealization (Q473.Polar.blockRealization ρ) H).PosDef}

def BettiComparison.automorphism {R : Type} [Ring R] [StarRing R] {N : ℕ}
    (D : BettiComparison R N) (H : FourMatrix R) (h : Valid D.realAction H) :
    PositiveAutomorphism D.realAction :=
  ⟨H, (D.valid_automorphism H h).1, (D.valid_automorphism H h).2, h.1⟩

namespace PolarizedTorus

variable (P : PolarizedTorus Z)

/-- Statement of the fine-moduli property on the fourth power. Only
Riemann-positive unimodular forms are used. Equality supplies an
isomorphism carrying the actual marked points to each other. -/
def Classifies (P : PolarizedTorus Z) (F : IntermediateField K (AlgebraicClosure K))
    (u : ℕ) (Y : Type*) : Prop :=
  letI := Z.starF F
  letI := Z.rosati
  letI := (P.torsion u).fixedModule F
  letI := ((P.torsion u).actual F).pairModule
  ∃ point : ∀ (H : PositiveAutomorphism (Z.bettiF F).realAction)
      (α : LevelFrame (fun x y => standardFour Z.X.dim u x y)
        (fun x y => standardFour Z.X.dim u x (levelOperator H.val y))),
        (P.torsion u).RationalMark F α.val → Y,
    ∀ H J α β hα hβ, point H α hα = point J β hβ →
      NaturalFrameIso (P.torsion u) H.val J.val α.val β.val

theorem classification {W : Type*} (fine : P.Classifies F u W)
    (adj : Z.IntegralAdjoint) :
    letI := Z.rosati
    letI := Z.starF F
    letI := (P.torsion u).geometricModule
    letI := (P.torsion u).fixedModule F
    letI := ((P.torsion u).actual F).pairModule
    Nonempty (FineClassification (T := LevelSpace Z.X.dim u) W (Z.bettiF F).realAction
      (productPairing (symplecticForm Z.X.dim (ZMod (3 ^ u)))
        (P.fixed_adjoint u adj F)).pair) := by
  let _ := Z.rosati
  let _ := Z.starF F
  let _ := (P.torsion u).geometricModule
  let _ := (P.torsion u).fixedModule F
  let _ := ((P.torsion u).actual F).pairModule
  obtain ⟨point, separates⟩ := fine
  refine ⟨{
    principal := Valid (Z.bettiF F).realAction
    criterion := fun _ h => h
    finite := Z.finite_polarIso F
    Z := LevelFour (LevelSpace Z.X.dim u)
    standard := fun x y => standardFour Z.X.dim u x y
    base := ⟨AddEquiv.refl _, ?_⟩
    point := fun H h α => point ((Z.bettiF F).automorphism H h) α
      ((P.torsion u).rationalMark F α.val)
    separates := fun H J h j α β eq =>
      (separates ((Z.bettiF F).automorphism H h)
        ((Z.bettiF F).automorphism J j) α β _ _ eq).geometric.polarIso
  }⟩
  intro x y
  rw [WeilForm.pair, WeilForm.operator_one]
  rfl

/-- The field embedding carries the fixed cyclotomic generator to
the chosen Weil root in the fixed algebraic closure. -/
def ClassifiesOver (P : PolarizedTorus Z) (F : IntermediateField K (AlgebraicClosure K))
    (u : ℕ) (ζ : AlgebraicClosure K) (y : Y ⟶ ptSpec k) : Prop :=
  ∀ [IsCyclotomicExtension {3 ^ u} ℚ k] (a : Algebra k ((P.torsion u).levelField F)), letI := a
    IsScalarTower ℚ k ((P.torsion u).levelField F) →
    (algebraMap k ((P.torsion u).levelField F)
      (IsCyclotomicExtension.zeta (3 ^ u) ℚ k)).val = ζ →
    P.Classifies F u (FieldPoints y ((P.torsion u).levelField F))

theorem marked_points (adj : Z.IntegralAdjoint) (jz : RightJZ ↥(fixedEndRing Z.X F))
    (hm : 0 < Z.X.dim) (hu : 1 < 3 ^ u) {ζ : AlgebraicClosure K}
    (hζ : IsPrimitiveRoot ζ (3 ^ u)) (hw : P.WeilEquivariance u ζ)
    (fine : P.ClassifiesOver F u ζ y) :
    Nonempty (MarkedPoints y (P.levelSources F adj jz hm hu hζ hw)) := by
  refine ⟨?_⟩
  intro _ a tower he
  let _ := a
  exact Classical.choice (P.classification (fine a tower (congrArg Subtype.val he)) adj)

end PolarizedTorus
end Q473.PolarBridge
end
