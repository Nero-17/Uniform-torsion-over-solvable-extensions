import Q473Plus.Effect.HomogeneousEquation
import Q473Plus.Effect.ProperCut
import Q473Plus.Effect.PrescribedLog
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {X : Scheme.{0}} [IsIntegral X] {l n : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [IsProper π] [Smooth π] [IsClosedImmersion (prod.lift π g)]

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxSize 1800 in
theorem log_nondensity [Encodable K] (e : Fin n ≃ I)
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (NumberField.RingOfIntegers K))
    (D : X.Modules) (line : isLineModule D)
    (solver : Input × ℤ →. Cut) (L : X.Modules) (iso : L ≅ D)
    (correct : prescribedLog π L D g solver)
    (machine : Nat.Partrec.Code) (impl : Implements machine solver)
    (refs : SchemeReferences) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim X = dim) (general : ratioDimension π D = dim)
    (ext : NormalizedExtension) :
    letI := baseField π
    ∃ (m : ℕ) (C : (Fin m → Fin n) → K),
      (∀ i : live g, ∑ u, C u • ∏ a, genericRatios g i (e (u a)) ≠ 0) ∧
      (∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
      ∀ v : Fin n → K, hasCoordinates (y ≫ g) (v ∘ e.symm) →
        ∑ w, C w * ∏ a, v (w a) = 0) ∧
      ∃ Z : Set X, IsClosed Z ∧ genericPoint X ∉ Z ∧
        ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ → y (IsLocalRing.closedPoint K) ∈ Z := by
  letI := baseField π
  obtain ⟨m,C,nz,zero⟩ := homogeneous_equation π g e b₀ D line solver
    (prescribedEmpty_of_log π iso g solver correct n) machine impl refs hd dimension general ext
  let i := (has_live g).some
  exact ⟨m,C,nz,zero,proper_cut π g e C i (nz i) zero⟩
end
end Q473Plus.Effect.Payload
