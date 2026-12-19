import Q473.PolarBridge.Classifier

namespace Q473.PolarBridge

open Q473.Polar Matrix
open scoped Matrix.Module

variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]

/-- The geometric input refers only to valid forms and symplectic markings. -/
structure ValidData (Y : Type*) (G V M Gal : Type)
    [AddCommGroup G] [AddCommGroup V] [AddCommGroup M]
    (ρ : R →+* Matrix ι ι ℝ) (pair : FourMatrix R → G × G → G × G → V)
    (red : M →+ G × G) (σ : Gal → (G ≃+ G)) where
  points : ∀ H : ValidForm ρ, SymplecticMark pair H.val → Y
  Iso : ValidForm ρ → ValidForm ρ → Type
  hom : ∀ H K, Iso H K → (M ≃+ M)
  faithful : ∀ H K, Function.Injective (hom H K)
  torsion : ∀ H K, Iso H K → G × G → G × G
  comparison : ∀ H K f x, red (hom H K f x) = torsion H K f (red x)
  classify : ∀ (H K : ValidForm ρ) (α : SymplecticMark pair H.val)
    (β : SymplecticMark pair K.val), points H α = points K β →
    ∃ f : Iso H K, ∀ x, torsion H K f (α.val x) = β.val x
  conjugate : ∀ H K, Gal → Iso H K → Iso H K
  conjugation : ∀ H K τ f x, red (hom H K (conjugate H K τ f) x) =
    blockAction (σ τ) (torsion H K f ((blockAction (σ τ)).symm (red x)))
  automorphisms : ∀ H K (f g : Iso H K), Nonempty (FiniteOrbit (hom H K f) (hom H K g))

namespace ValidData

variable {Y : Type*} {G V M Gal : Type} [AddCommGroup G] [AddCommGroup V] [AddCommGroup M]
  {ρ : R →+* Matrix ι ι ℝ} {pair : FourMatrix R → G × G → G × G → V}
  {red : M →+ G × G} {σ : Gal → (G ≃+ G)} (D : ValidData Y G V M Gal ρ pair red σ)

def totalHom (H K : FourMatrix R) (f : TotalIso ρ D.Iso H K) : M ≃+ M :=
  D.hom ⟨H, f.source⟩ ⟨K, f.target⟩ f.iso

def totalTorsion (H K : FourMatrix R) (f : TotalIso ρ D.Iso H K) : G × G → G × G :=
  D.torsion ⟨H, f.source⟩ ⟨K, f.target⟩ f.iso

def totalConjugate (H K : FourMatrix R) (τ : Gal) (f : TotalIso ρ D.Iso H K) :
    TotalIso ρ D.Iso H K :=
  ⟨f.source, f.target, D.conjugate ⟨H, f.source⟩ ⟨K, f.target⟩ τ f.iso⟩

theorem totalClassify (H K : FourMatrix R) (α β : (G × G) ≃+ (G × G))
    (hH : Valid ρ H) (hK : Valid ρ K)
    (hα : ∀ x y, pair H (α x) (α y) = pair 1 x y)
    (hβ : ∀ x y, pair K (β x) (β y) = pair 1 x y)
    (h : totalPoints ρ pair D.points H α = totalPoints ρ pair D.points K β) :
    ∃ f : TotalIso ρ D.Iso H K, ∀ x, D.totalTorsion H K f (α x) = β x := by
  rw [totalPoints_valid ρ pair D.points H α hH hα,
    totalPoints_valid ρ pair D.points K β hK hβ] at h
  obtain ⟨f, hf⟩ := D.classify ⟨H, hH⟩ ⟨K, hK⟩ ⟨α, hα⟩ ⟨β, hβ⟩ h
  exact ⟨⟨hH, hK, f⟩, hf⟩

noncomputable def toModuliData [StarRing R] [Module (Matrix (Fin 2) (Fin 2) R) G]
    {u n : ℕ} (positive : 0 < u)
    (expG : ∀ x : G, (3 : ℕ) ^ u • x = 0) (expV : ∀ x : V, (3 : ℕ) ^ u • x = 0)
    (basis : M ≃+ (Fin n → ℤ)) (ker : ∀ y, red y = 0 → ∃ z, y = (3 : ℕ) ^ u • z)
    (scale : ∀ (a : ℤ) H x y, pair (a • H) x y = a • pair H x y)
    (bil : ∀ (a : ℕ) x y, pair 1 (a • x) (a • y) = a ^ 2 • pair 1 x y)
    (pull : ∀ B x y, pair (star B * B) x y = pair 1 (levelOperator B x) (levelOperator B y))
    (rational : ∀ τ (B : Matrix (Fin 2) (Fin 2) R) x, σ τ (B • x) = B • σ τ x)
    (descent : ∀ H K (f : D.Iso H K), (∀ τ, D.conjugate H K τ f = f) →
      ∃ F G : FourMatrix R, F * G = 1 ∧ G * F = 1 ∧ star F * K.val * F = H.val) :
    ModuliData Y ρ where
  u := u
  positive := positive
  G := G
  V := V
  M := M
  expG := expG
  expV := expV
  n := n
  basis := basis
  red := red
  ker := ker
  pair := pair
  scale := scale
  bil := bil
  pull := pull
  points := totalPoints ρ pair D.points
  Iso := TotalIso ρ D.Iso
  hom := D.totalHom
  faithful := by
    intro H K f g h
    apply totalIso_ext
    exact D.faithful ⟨H, f.source⟩ ⟨K, f.target⟩ h
  torsion := D.totalTorsion
  comparison := fun H K f x => D.comparison ⟨H, f.source⟩ ⟨K, f.target⟩ f.iso x
  classify := fun H K α β h₁ h₂ h₃ h₄ =>
    D.totalClassify H K α β ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
  Gal := Gal
  σ := σ
  rational := rational
  conjugate := D.totalConjugate
  conjugation := fun H K τ f x => D.conjugation ⟨H, f.source⟩ ⟨K, f.target⟩ τ f.iso x
  automorphisms := fun H K f g => D.automorphisms ⟨H, f.source⟩ ⟨K, f.target⟩ f.iso g.iso
  descent := by
    intro H K f h
    apply descent ⟨H, f.source⟩ ⟨K, f.target⟩ f.iso
    intro τ
    let project : TotalIso ρ D.Iso H K → D.Iso ⟨H, f.source⟩ ⟨K, f.target⟩ :=
      fun g => g.iso
    exact congrArg project (h τ)

end ValidData

end Q473.PolarBridge
