import Q473.PolarBridge.Geometry

/-! Extend the point map and isomorphism types from polarized marked objects. -/

namespace Q473.PolarBridge

open Q473.Polar Matrix

variable {R ι Y : Type*} [Ring R] [Fintype ι] [DecidableEq ι]
variable {G V : Type} [AddCommGroup G]

def Valid (ρ : R →+* Matrix ι ι ℝ) (H : FourMatrix R) : Prop :=
  (blockRealization (blockRealization ρ) H).PosDef ∧
    (blockRealization (blockRealization ρ) H).det = 1

abbrev ValidForm (ρ : R →+* Matrix ι ι ℝ) := {H : FourMatrix R // Valid ρ H}

abbrev SymplecticMark (pair : FourMatrix R → G × G → G × G → V) (H : FourMatrix R) :=
  {α : (G × G) ≃+ (G × G) // ∀ x y, pair H (α x) (α y) = pair 1 x y}

theorem valid_one (ρ : R →+* Matrix ι ι ℝ) : Valid ρ 1 := by
  unfold Valid
  rw [map_one, Matrix.det_one]
  exact ⟨Matrix.PosDef.one, rfl⟩

/-- The identity polarization with the original marking supplies a point even
when a proposed input is invalid. -/
noncomputable def totalPoints (ρ : R →+* Matrix ι ι ℝ)
    (pair : FourMatrix R → G × G → G × G → V)
    (points : ∀ H : ValidForm ρ, SymplecticMark pair H.val → Y)
    (H : FourMatrix R) (α : (G × G) ≃+ (G × G)) : Y := by
  classical
  exact if h : Valid ρ H ∧ ∀ x y, pair H (α x) (α y) = pair 1 x y then
    points ⟨H, h.1⟩ ⟨α, h.2⟩
  else points ⟨1, valid_one ρ⟩ ⟨AddEquiv.refl _, fun _ _ => rfl⟩

theorem totalPoints_valid (ρ : R →+* Matrix ι ι ℝ)
    (pair : FourMatrix R → G × G → G × G → V)
    (points : ∀ H : ValidForm ρ, SymplecticMark pair H.val → Y)
    (H : FourMatrix R) (α : (G × G) ≃+ (G × G)) (hH : Valid ρ H)
    (hα : ∀ x y, pair H (α x) (α y) = pair 1 x y) :
    totalPoints ρ pair points H α = points ⟨H, hH⟩ ⟨α, hα⟩ := by
  unfold totalPoints
  rw [dif_pos (And.intro hH hα)]

/-- Each isomorphism carries the validity proofs for its source and target. -/
structure TotalIso (ρ : R →+* Matrix ι ι ℝ) (Iso : ValidForm ρ → ValidForm ρ → Type)
    (H K : FourMatrix R) where
  source : Valid ρ H
  target : Valid ρ K
  iso : Iso ⟨H, source⟩ ⟨K, target⟩

theorem totalIso_empty (ρ : R →+* Matrix ι ι ℝ) (Iso : ValidForm ρ → ValidForm ρ → Type)
    (H K : FourMatrix R) (h : ¬ Valid ρ H ∨ ¬ Valid ρ K) :
    IsEmpty (TotalIso ρ Iso H K) :=
  ⟨fun f => h.elim (fun hn => hn f.source) (fun hn => hn f.target)⟩

theorem totalIso_ext {ρ : R →+* Matrix ι ι ℝ} {Iso : ValidForm ρ → ValidForm ρ → Type}
    {H K : FourMatrix R} {f g : TotalIso ρ Iso H K} (h : f.iso = g.iso) : f = g := by
  cases f
  cases g
  cases h
  rfl

end Q473.PolarBridge
