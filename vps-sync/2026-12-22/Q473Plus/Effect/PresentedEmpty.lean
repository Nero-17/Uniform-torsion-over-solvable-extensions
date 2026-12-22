import Q473Plus.Effect.AtlasLaws
import Q473Plus.Effect.EmptyReturn
import Q473Plus.Effect.SmoothInputs
import Q473Plus.Effect.FieldEncodes
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
open scoped Classical
variable {X : Scheme.{0}} {K R I : Type} [Field K] [NumberField K] [DecidableEq K]
  [CommRing R] [Algebra K R] [Fintype I] (π : X ⟶ Spec (CommRingCat.of K))
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] {n m u w : ℕ}

def patchCode (α : K) (x : Fin n → R) (patch : EqPatch) : Prop :=
    patch.1 = n ∧
    ∀ (F : Type) [Field F] [Algebra K F] (xs : List F),
      holds patch (algebraMap K F α) xs ↔
      ∃ y : Spec (CommRingCat.of F) ⟶ X,
        y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K F)) ∧
        ∃ h : y (IsLocalRing.closedPoint F) ∈ j ''ᵁ ⊤, pointTuple j x y h = xs

def presentedEmpty (D : X.Modules) (g : X ⟶ projective I) (e : Fin m ≃ I)
    (α : K) (x : Fin n → R) (field : Coeff) (patch : EqPatch) (p : Packet)
    {z : Fin u → R} {z' : Fin w → R} (P : ChartSystem j z) (Q : ChartSystem j z') : Prop :=
    Represents field α ∧ patchCode π j α x patch ∧ p.2.2.1 = [] ∧
      Nonempty (tensorLine ((Scheme.Modules.pullback (𝟙 X)).obj D) Q.M ≅ P.M) ∧
      isLineModule P.M ∧ isLineModule Q.M ∧
      (∀ z : X, ∃ k, spansAt P.M (P.s k) z trivial) ∧
      (∀ z : X, ∃ k, spansAt Q.M (Q.s k) z trivial) ∧
      (generatorLaw π j P α x p.1.1 ∧ generatorLaw π j Q α x p.1.2) ∧
      (generatorLaw π j P α x p.2.1.1 ∧ generatorLaw π j Q α x p.2.1.2) ∧
      contactLaw π j g e α x p.2.2

def solvedEmpty (α : K) (x : Fin n → R)
    {z : Fin u → R} {z' : Fin w → R} (P : ChartSystem j z) (Q : ChartSystem j z')
    (N : ℤ) (out : Cut) (m : ℕ) : Prop :=
    out.1 = 0 ∧ IsClosed (exceptionSet j α x out.2) ∧ exceptionSet j α x out.2 ≠ Set.univ ∧
    ∃ (W G : Type) (_ : LinearOrderedCommGroupWithZero G),
    ∃ (v : W → Valuation K G) (norm : W → ℕ)
      (primitive : W → (Fin m → K) → Prop)
      (coords : (Spec (CommRingCat.of K) ⟶ X) → (Fin m → K) → Prop),
    ∀ (y : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ X),
      y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) →
      y (IsLocalRing.closedPoint (AlgebraicClosure K)) ∉ exceptionSet j α x out.2 →
      y (IsLocalRing.closedPoint (AlgebraicClosure K)) ∉ (⊤ : X.IdealSheafData).support →
      ∀ z : Spec (CommRingCat.of K) ⟶ X, z ≫ π = 𝟙 _ →
        Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ z = y →
        Module.finrank K K ≤ 1 →
        (∃! t, t ≫ 𝟙 X = y) ∧
        ∀ t, t ≫ 𝟙 X = y → P.heightAt t - Q.heightAt t ≤
          (∑ᶠ w, if homogeneousHit (RingHom.id K) (v w) [1] True (coords z) (primitive w)
            then Real.log (norm w) else 0) / Module.finrank ℚ K +
          Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K +
          ((1/2 : ℚ) : ℝ) * (P.heightAt t - Q.heightAt t) + N
end
end Q473Plus.Effect.Payload
