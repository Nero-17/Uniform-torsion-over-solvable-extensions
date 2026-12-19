import Q473Plus.Effect.IdentityPresentation
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory
noncomputable section
open scoped Classical
variable {K W Γ : Type} [Field K] [NumberField K] [LinearOrderedCommGroupWithZero Γ]
    {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of K)) {n : ℕ}

theorem rational_empty_bound (Z : Set X)
    (P Q : (Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ X) → ℝ)
    (N : ℤ) (v : W → Valuation K Γ) (norm : W → ℕ)
    (primitive : W → (Fin n → K) → Prop)
    (coords : (Spec (CommRingCat.of K) ⟶ X) → (Fin n → K) → Prop)
    (valid : ∀ (y : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ X),
      y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) →
      y (IsLocalRing.closedPoint (AlgebraicClosure K)) ∉ Z →
      y (IsLocalRing.closedPoint (AlgebraicClosure K)) ∉ (⊤ : X.IdealSheafData).support →
      ∀ z : Spec (CommRingCat.of K) ⟶ X, z ≫ π = 𝟙 _ →
        Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ z = y →
        Module.finrank K K ≤ 1 →
        (∃! t, t ≫ 𝟙 X = y) ∧
        ∀ t, t ≫ 𝟙 X = y → P t - Q t ≤
          (∑ᶠ w, if homogeneousHit (RingHom.id K) (v w) [1] True (coords z) (primitive w)
            then Real.log (norm w) else 0) / Module.finrank ℚ K +
          Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K +
          ((1/2 : ℚ) : ℝ) * (P t - Q t) + N) :
    ∀ z : Spec (CommRingCat.of K) ⟶ X, z ≫ π = 𝟙 _ →
      let y := Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ z
      y (IsLocalRing.closedPoint (AlgebraicClosure K)) ∉ Z →
      Module.finrank K K ≤ 1 →
      ∀ t : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ X, t ≫ 𝟙 X = y →
      P t - Q t ≤ Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K +
        ((1/2 : ℚ) : ℝ) * (P t - Q t) + N := by
  intro z hz y outside deg t ht
  have h := valid y (lift_rational π z hz _).1 outside (fun h => h) z hz rfl deg
  have b := h.2 t ht
  rw [empty_count (RingHom.id K) v norm _ (fun _ => True) (coords z) primitive,zero_add] at b
  exact b
end
end Q473Plus.Effect.Payload
