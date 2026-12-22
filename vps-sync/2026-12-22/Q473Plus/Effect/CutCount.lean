import Q473Plus.Effect.CutGeneral
import Q473Plus.Effect.ProjectiveFin
import Q473Plus.Effect.AffinePromised
namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily Ranked
open UniformBombieriLang.BirationalTypes
variable {R : Type} [Field R] [CharZero R]
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
theorem cut_count {I L : Type} [Field L] [Algebra R L] [FiniteDimensional R L]
    [Fintype I] {J : I → Type} [∀ i, Finite (J i)]
    (A : ∀ i, Set (MvPolynomial (J i) R)) (D : ℕ)
    (citations : SchemeCitations)
    (geometry : ∀ {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
      {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (CommRingCat.of E))
      [Smooth t] [IsProper t] {I : Type} [Fintype I] (g : X ⟶ projective I)
      [IsClosedImmersion (prod.lift t g)], schnellOnModel t ∧
      ∀ d, 1 ≤ d → d ≤ D → ∀ n m : Fin d → ℕ, ∃ M, cotangentFrames t n m M)
    (gt : ∀ i, ∀ {E K : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field K] [Algebra E K]
      (ι : R →+* E) (y : algebraPoints (MvPolynomial.map ι '' A i) K),
      GeneralType E (IntermediateField.adjoin E (Set.range y.val)))
    (bound : Ranked R → ℕ)
    (count : ∀ i d, 1 ≤ d → d ≤ D → Promised (cutRanked (A i) d) →
      familyBound (cutRanked (A i) d).family (bound (cutRanked (A i) d)))
    (hd : Module.finrank R L ≤ D) {Y : Type}
    (chart : (Σ i, points (A i) L) → Y) (cover : Function.Surjective chart) :
    Finite Y ∧ Nat.card Y ≤ ∑ i, degreeMaximum D (fun d => bound (cutRanked (A i) d)) := by
  apply cut_degree_charts A D (fun i d => bound (cutRanked (A i) d)) _ hd chart cover
  intro i d pos le
  apply count i d pos le
  change (cutFamily (A i) d).FibreGeneralType
  refine cut_general (A i) d (scheme_references citations) ?_ (gt i)
  intro E _ _ _ X _ t _ _ I _ g _
  exact ⟨projective_fin t g,(geometry t g).1,(geometry t g).2 d pos le⟩
#print axioms cut_count
end Q473Plus.Effect.Degree
