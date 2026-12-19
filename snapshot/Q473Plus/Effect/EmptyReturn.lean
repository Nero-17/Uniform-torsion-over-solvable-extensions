import Q473Plus.Effect.RationalEmptyBound
import Q473Plus.Effect.SheafReturn
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K S J : Type} [Field K] [NumberField K] [DecidableEq K]
  [Field S] [Algebra K S] [Fintype J] [Encodable J]
  (A : J → Subalgebra K S) {l b c m : ℕ}
  (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))
  (i : J) (ι : Spec (CommRingCat.of (A i)) ⟶ X) [IsOpenImmersion ι]
  (π : X ⟶ Spec (CommRingCat.of K))

open scoped Classical
theorem empty_return {W Γ : Type} [LinearOrderedCommGroupWithZero Γ] {n : ℕ} (ext : NormalizedExtension) (α : K)
    (gen : IntermediateField.adjoin ℚ {α} = ⊤) (x : Fin m → A i)
    (eqs : List (Atlas.Formula K (Fin m))) (rel : relations x eqs)
    (hbase : ι ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (A i))))
    (full : Algebra.adjoin K (Set.range x) = ⊤)
    (p : Packet) (N : ℤ) (out : Cut)
    (hp : realizesPair A H T α b c i x p.1)
    (P : ChartSystem ι (posCoords A H i b c)) (Q : ChartSystem ι (negCoords A H T i c))
    (solved : ∃ j : J, [i][out.1]? = some j ∧
      IsClosed (exceptionSet ι α x out.2) ∧ exceptionSet ι α x out.2 ≠ Set.univ)
    (v : W → Valuation K Γ) (norm : W → ℕ)
    (primitive : W → (Fin n → K) → Prop)
    (coords : (Spec (CommRingCat.of K) ⟶ X) → (Fin n → K) → Prop)
    (valid : ∀ (y : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ X),
      y ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) →
      y (IsLocalRing.closedPoint (AlgebraicClosure K)) ∉ exceptionSet ι α x out.2 →
      y (IsLocalRing.closedPoint (AlgebraicClosure K)) ∉ (⊤ : X.IdealSheafData).support →
      ∀ z : Spec (CommRingCat.of K) ⟶ X, z ≫ π = 𝟙 _ →
        Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ z = y →
        Module.finrank K K ≤ 1 →
        (∃! t, t ≫ 𝟙 X = y) ∧
        ∀ t, t ≫ 𝟙 X = y → P.heightAt t - Q.heightAt t ≤
          (∑ᶠ w, if homogeneousHit (RingHom.id K) (v w) [1] True (coords z) (primitive w)
            then Real.log (norm w) else 0) / Module.finrank ℚ K +
          Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K +
          ((1/2 : ℚ) : ℝ) * (P.heightAt t - Q.heightAt t) + N) :
    returnLaw α (equations α gen eqs) p N out := by
  obtain ⟨_,_,_,proper⟩ := solved
  exact sheaf_return A H T i ι π ext α gen x eqs rel hbase full p N out proper hp P Q
    (rational_empty_bound π _ P.heightAt Q.heightAt N v norm primitive coords valid)
end
end Q473Plus.Effect.Payload
