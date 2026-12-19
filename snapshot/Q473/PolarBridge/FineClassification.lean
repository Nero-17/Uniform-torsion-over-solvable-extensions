import Q473.PolarBridge.TorsionConjugation
import Q473.PolarBridge.Classifier

noncomputable section
namespace Q473.PolarBridge

open Q473.Variety Q473.ModelBridge

variable {K : Type} [Field K] {X : AbelianVariety K}
    {F : IntermediateField K (AlgebraicClosure K)} [StarRing ↥(geometricEndRing X)]

/-- The units giving an isomorphism of two polarized fourth powers. -/
abbrev PolarIso (H J : FourMatrix ↥(fixedEndRing X F)) :=
  {f : (FourMatrix ↥(geometricEndRing X))ˣ //
    star f.val * fieldMatrixMap X F J * f.val = fieldMatrixMap X F H}

def PolarIso.twist {H J : FourMatrix ↥(fixedEndRing X F)}
    (τ : ↥F.fixingSubgroup)
    (compat : ∀ r, conjEntry X (fixingElement F τ) (star r) =
      star (conjEntry X (fixingElement F τ) r))
    (f : PolarIso H J) : PolarIso H J := by
  let s := fixingElement F τ
  refine ⟨Units.map (conjFour X s).toMonoidHom f.val, ?_⟩
  change star (conjFour X s f.val.val) * fieldMatrixMap X F J * conjFour X s f.val.val =
    fieldMatrixMap X F H
  have h := congrArg (conjFour X (fixingElement F τ)) f.property
  rw [map_mul, map_mul, conjFour_star X _ compat, conjFour_fixed X F,
    conjFour_fixed X F] at h
  exact h

variable {T V : Type} [AddCommGroup T] [AddCommGroup V] [Module ↥(geometricEndRing X) T]
    {N : ℕ} {Y : Type*}

abbrev LevelFour (T : Type) := (T × T) × (T × T)

/-- Symplectic frames in the standard coordinates of the moduli problem. -/
abbrev LevelFrame {Z : Type} [AddCommGroup Z] (e : Z → Z → V)
    (p : LevelFour T → LevelFour T → V) :=
  {α : Z ≃+ LevelFour T // ∀ x y, p (α x) (α y) = e x y}

/-- Fine level classification on the fixed underlying fourth power.
The reference frame is for the original product polarization.
The point map is only required on principal polarizations. -/
structure FineClassification (Y : Type*)
    (ρ : ↥(fixedEndRing X F) →+* Matrix (Fin N) (Fin N) ℝ)
    (pair : FourMatrix ↥(fixedEndRing X F) → LevelFour T → LevelFour T → V) where
  principal : FourMatrix ↥(fixedEndRing X F) → Prop
  criterion : ∀ H, Valid ρ H → principal H
  finite : ∀ H, principal H → Finite (PolarIso H H)
  Z : Type
  [groupZ : AddCommGroup Z]
  standard : Z → Z → V
  base : LevelFrame standard (pair 1)
  point : ∀ H, principal H → LevelFrame standard (pair H) → Y
  separates : ∀ H J (h : principal H) (j : principal J)
    (α : LevelFrame standard (pair H)) (β : LevelFrame standard (pair J)),
    point H h α = point J j β →
    ∃ f : PolarIso H J, ∀ z, torsionOperator f.val.val (α.val z) = β.val z

namespace FineClassification

variable {ρ : ↥(fixedEndRing X F) →+* Matrix (Fin N) (Fin N) ℝ}
    {pair : FourMatrix ↥(fixedEndRing X F) → LevelFour T → LevelFour T → V}
    (D : FineClassification Y ρ pair)

def frame (H : ValidForm ρ) (α : SymplecticMark pair H.val) :
    letI := D.groupZ
    LevelFrame D.standard (pair H.val) := by
  letI := D.groupZ
  exact ⟨D.base.val.trans α.val, fun x y =>
    (α.property (D.base.val x) (D.base.val y)).trans (D.base.property x y)⟩

def marked (H : ValidForm ρ) (α : SymplecticMark pair H.val) : Y :=
  D.point H.val (D.criterion H.val H.property) (D.frame H α)

theorem classify (H J : ValidForm ρ) (α : SymplecticMark pair H.val)
    (β : SymplecticMark pair J.val) (eq : D.marked H α = D.marked J β) :
    ∃ f : PolarIso H.val J.val, ∀ x, torsionOperator f.val.val (α.val x) = β.val x := by
  letI := D.groupZ
  obtain ⟨f, hf⟩ := D.separates H.val J.val (D.criterion _ H.property) (D.criterion _ J.property)
    (D.frame H α) (D.frame J β) eq
  refine ⟨f, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := D.base.val.surjective x
  exact hf z

end FineClassification
end Q473.PolarBridge
end
