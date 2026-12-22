import Q473Plus.Effect.LiveEquation
import Q473Plus.Effect.FullLift
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {K I : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I] [DecidableEq I]
    {X : Scheme.{0}} [IsIntegral X] {l n : ℕ}
    (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
    [IsProper π] [Smooth π] [IsClosedImmersion (prod.lift π g)]

set_option maxHeartbeats 4400000 in
set_option synthInstance.maxSize 1800 in
theorem homogeneous_equation [Encodable K] (e : Fin n ≃ I)
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (NumberField.RingOfIntegers K))
    (D : X.Modules) (line : isLineModule D)
    (solver : Input × ℤ →. Cut) (prescribed : prescribedEmpty (n := n) π D g solver)
    (machine : Nat.Partrec.Code) (impl : Implements machine solver)
    (refs : SchemeReferences) {dim : ℕ} (hd : 0 < dim)
    (dimension : topologicalKrullDim X = dim) (general : ratioDimension π D = dim)
    (ext : NormalizedExtension) :
    letI := baseField π
    ∃ (m : ℕ) (C : (Fin m → Fin n) → K),
      (∀ i : live g, ∑ u, C u • ∏ a, genericRatios g i (e (u a)) ≠ 0) ∧
      ∀ y : Spec (CommRingCat.of K) ⟶ X, y ≫ π = 𝟙 _ →
      ∀ v : Fin n → K, hasCoordinates (y ≫ g) (v ∘ e.symm) →
        ∑ w, C w * ∏ a, v (w a) = 0 := by
  classical
  letI := baseField π
  letI := Fintype.ofFinite (live g)
  let d := (Fintype.equivFin (live g)).symm
  obtain ⟨m,C,nz,z⟩ := live_equation π g e d b₀ D line solver prescribed machine impl refs hd dimension general ext
  exact ⟨m,liftWords e d C,fullLift e d C π nz z⟩
end
end Q473Plus.Effect.Payload
