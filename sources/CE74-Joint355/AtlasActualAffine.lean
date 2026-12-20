import AtlasFractions
import Q473Plus.Effect.CandidateDominance
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [CharZero k]

theorem atlasActualAffine [Encodable k] [DecidableEq k]
    (a : Ranked k) (ha : ComplexPromised a)
    [IsIntegral a.family.B] [IsIntegral a.family.X]
    [IsAffine a.family.B] [IsAffine a.family.X]
    [IsDominant a.family.π] [LocallyOfFiniteType a.family.π]
    [LocallyOfFiniteType a.family.t]
    (fib : ∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r)
    (D : ℕ) (bd : topologicalKrullDim a.family.B ≤ D) (hd₀ : D < a.d) (hr : 0 < a.r)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked k) (m : ℕ), d.r = a.r → d.d = a.d →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → AtlasPowerMap d) : ComplexPromisedStep ⟨a,ha⟩ := by
  have nb : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  have rn : IsNoetherianRing Γ(a.family.B,⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top _⟩
  let e := a.family.X.isoSpec
  let u := a.family.B.isoSpec
  let g := e.inv ≫ a.family.π ≫ u.hom
  let f : Γ(a.family.B,⊤) →+* Γ(a.family.X,⊤) := (Spec.preimage g).hom
  have eq : Spec.map (CommRingCat.ofHom f) = g := Spec.map_preimage g
  have sq : e.inv ≫ a.family.π = Spec.map (CommRingCat.ofHom f) ≫ u.inv := by
    rw [eq]
    simp [g]
  have inj : Function.Injective f := by
    apply (ChildTags.candidate_dominant_iff u.inv f).mp
    rw [← sq]
    infer_instance
  letI := f.toAlgebra
  have ft : f.FiniteType := by
    change (CommRingCat.ofHom f).hom.FiniteType
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    rw [eq]
    unfold g
    infer_instance
  have alg : Algebra.FiniteType Γ(a.family.B,⊤) Γ(a.family.X,⊤) :=
    RingHom.finiteType_algebraMap.mp ft
  exact atlasFractions (R := Γ(a.family.B,⊤)) (S := Γ(a.family.X,⊤)) inj a ha e u sq
    fib D bd hd₀ hr solvers citations ext model
#print axioms atlasActualAffine
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
