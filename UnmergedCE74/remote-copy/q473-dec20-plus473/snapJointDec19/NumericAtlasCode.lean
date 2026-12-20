import NumericCode
import Q473Plus.Effect.AtlasRatio
import Q473Plus.Effect.ProjectiveChangeCode
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas
variable {K I J : Type} [Field K] [Encodable K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) (U : J → X.Opens) [∀ i, Nonempty (U i)]
  (aff : ∀ i, IsAffineOpen (U i)) (g : X ⟶ projective I) {n m : ℕ} (e : Fin n ≃ I)

def numericRatioCodes (a : Fin n) (j : Fin n) : FractionPair K n := (.var j,.var a)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
theorem numericAtlasCode (i : J) (base k : live g) (sub : U i ≤ projectiveOpen g k)
    (hv : ⊤ ≤ (atlasMap π U aff i) ⁻¹ᵁ projectiveOpen g k)
    (test : Formula K (Fin n) → Bool) (G : Fin m → FractionPair K n) :
    letI := baseField π
    let v := fun b => genericRatios g base (e b)
    ∀ x : Fin m → imageRing π (U i), Algebra.adjoin K (Set.range x) = ⊤ →
    (∀ p, test p = true ↔ chartExpression v p = 0) →
    (∀ j, representsFraction v (G j) (x j : X.functionField)) →
    ∃ hit : ∀ j, ∃ p, localFormulaCheck test G (numericRatioCodes (e.symm k.val) j) p = true,
      ∀ j, chartExpression x (numericCode test G (numericRatioCodes (e.symm k.val)) hit j) =
        chartScalar (atlasMap π U aff i) hv (allRatio g (e j) k) := by
  letI := baseField π
  let v := fun b => genericRatios g base (e b)
  dsimp only
  intro x full hz hg
  let A := imageRing π (U i)
  refine numericCode_correct test G v hz A.val (fun _ _ h => Subtype.ext h) x hg full
    (numericRatioCodes (e.symm k.val))
    (fun j => chartScalar (atlasMap π U aff i) hv (allRatio g (e j) k)) ?_
  intro j
  change representsFraction v _ ((chartScalar (atlasMap π U aff i) hv
    (allRatio g (e j) k) : imageRing π (U i)) : X.functionField)
  rw [atlas_scalar π U aff i sub]
  have hp := projective_fraction (K := K) g e base k (e j)
  rw [Equiv.symm_apply_apply] at hp
  exact hp
#print axioms numericAtlasCode
end Q473Plus.Effect.Payload
