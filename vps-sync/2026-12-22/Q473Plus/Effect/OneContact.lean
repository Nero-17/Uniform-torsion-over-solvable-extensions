import Q473Plus.Effect.EmptyCrossing
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory MvPolynomial
noncomputable section
variable {K F I W Γ : Type} [Field K] [Field F] {X : Scheme.{0}} {n : ℕ}

def polynomialValue (α : K) (n : ℕ) (p : Poly) : MvPolynomial (Fin n) K :=
  (p.map fun z => C (value α z.2) *
    (z.1.map fun i => if h : i < n then MvPolynomial.X (⟨i,h⟩ : Fin n) else 0).prod).sum

theorem one_value (α : K) (n : ℕ) :
    [oneEquation].map (polynomialValue α n) = [1] := by
  simp [oneEquation,polynomialValue,value]

theorem empty_cuts (n : ℕ) (K : Type) [Field K] :
    (∀ p ∈ [(1 : MvPolynomial (Fin n) K)], ∃ d, p.IsHomogeneous d) ∧
    ∀ (F : Type) [Field F] (r : K →+* F) (x : X) (u : Fin n → F),
      (x ∈ (⊤ : X.IdealSheafData).support ↔
        ∀ p ∈ [(1 : MvPolynomial (Fin n) K)], p.eval₂ r u = 0) := by
  constructor
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨0,by simpa using (isHomogeneous_C (Fin n) (1 : K))⟩
  · intro F _ r x u
    simp
    exact fun h => h

variable [LinearOrderedCommGroupWithZero Γ]

def homogeneousHit (r : K →+* F) (v : Valuation F Γ) (E : List (MvPolynomial (Fin n) K))
    (allowed : Prop) (coordinates primitive : (Fin n → F) → Prop) : Prop :=
  allowed ∧ ∃ u, coordinates u ∧ primitive u ∧
    ∀ p ∈ E, p ≠ 0 → ∃ a : F, ((∀ i, v (a * r (p.coeff i)) ≤ 1) ∧
      ∃ i, v (a * r (p.coeff i)) = 1) ∧ v (a * p.eval₂ r u) < 1

theorem empty_count (r : K →+* F) (v : W → Valuation F Γ) (N : W → ℕ) (d : ℕ)
    (allowed : W → Prop) (coordinates : (Fin n → F) → Prop)
    (primitive : W → (Fin n → F) → Prop) :
    letI := Classical.propDecidable
    (∑ᶠ w, if homogeneousHit r (v w) [1] (allowed w) coordinates (primitive w)
      then Real.log (N w) else 0) / d = 0 := by
  classical
  apply no_count
  rintro w ⟨_,u,_,_,h⟩
  exact one_no_contact (v w) r u (h 1 (by simp) one_ne_zero)
end
end Q473Plus.Effect.Payload
