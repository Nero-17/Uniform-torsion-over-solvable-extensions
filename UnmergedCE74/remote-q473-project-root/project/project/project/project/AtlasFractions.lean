import AtlasNoetherian
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 800000
variable {R S : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CommRing S] [IsDomain S]
variable {k : Type} [Field k] [CharZero k]

theorem atlasFractions [Encodable k] [DecidableEq k] [Algebra R S] [Algebra.FiniteType R S]
    (inj : Function.Injective (algebraMap R S))
    (a : Ranked k) (ha : ComplexPromised a)
    (e : a.family.X ≅ Spec (CommRingCat.of S)) (u : a.family.B ≅ Spec (CommRingCat.of R))
    (sq : e.inv ≫ a.family.π = Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ u.inv)
    [LocallyOfFiniteType a.family.t]
    (fib : ∀ b, topologicalKrullDim ↥(a.family.π ⁻¹' {b}) < a.r)
    (D : ℕ) (bd : topologicalKrullDim a.family.B ≤ D) (hd₀ : D < a.d) (hr : 0 < a.r)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked k) (m : ℕ), d.r = a.r → d.d = a.d →
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → AtlasPowerMap d) : ComplexPromisedStep ⟨a,ha⟩ := by
  let φ : k →+* R := (Spec.preimage (u.inv ≫ a.family.t)).hom
  let ψ : k →+* FractionRing R := (algebraMap R (FractionRing R)).comp φ
  have char : CharZero (FractionRing R) := charZero_of_injective_ringHom ψ.injective
  have faith : FaithfulSMul R (FractionRing S) :=
    (faithfulSMul_iff_algebraMap_injective R (FractionRing S)).mpr
      ((IsFractionRing.injective S (FractionRing S)).comp inj)
  letI := FractionRing.liftAlgebra R (FractionRing S)
  letI := FractionRing.isScalarTower_liftAlgebra R (FractionRing S)
  have eb : Algebra.EssFiniteType S (FractionRing S) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors S)
  have ea := Algebra.EssFiniteType.comp R S (FractionRing S)
  have ef := Algebra.EssFiniteType.of_comp R (FractionRing R) (FractionRing S)
  have comm : (algebraMap S (FractionRing S)).comp (algebraMap R S) =
      (algebraMap (FractionRing R) (FractionRing S)).comp (algebraMap R (FractionRing R)) :=
    (IsScalarTower.algebraMap_eq R S (FractionRing S)).symm.trans
      (IsScalarTower.algebraMap_eq R (FractionRing R) (FractionRing S))
  exact atlasAffineFull (FractionRing R) (FractionRing S) comm a ha e u sq fib D bd hd₀ hr
    solvers citations ext model
#print axioms atlasFractions
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
