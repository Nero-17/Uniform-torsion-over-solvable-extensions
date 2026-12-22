import Q473Plus.Effect.FieldOfBasis
import Q473Plus.Effect.SeedIntegral
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open NumberField CategoryTheory AlgebraicGeometry Atlas Polynomial
set_option synthInstance.maxSize 4500
set_option maxHeartbeats 2400000
variable {K Ω : Type} [Field K] [NumberField K] [Encodable K] [DecidableEq K]
  [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (machine : UniformLogMachine)
  (p : K[X]) (P : ℤ[X]) (hp : 0 < p.natDegree)
  (good : seedPrimeTest P = true) (dv : p ∣ P.map (algebraMap ℤ K))
  (deg : P.natDegree = Module.finrank ℚ K * p.natDegree)
noncomputable def seedIntegralFieldOfBasis
    [Encodable (AdjoinRoot p)] [DecidableEq (AdjoinRoot p)]
    (ι : AdjoinRoot p →ₐ[K] Ω) :
    letI : Fact (Irreducible p) := ⟨seedIntegral_sound K p P hp good dv deg⟩
    letI : FiniteDimensional K (AdjoinRoot p) := (AdjoinRoot.powerBasis (Polynomial.ne_zero_of_natDegree_gt hp)).finite
    letI : NumberField (AdjoinRoot p) := NumberField.of_module_finite K _
    letI : Algebra (AdjoinRoot p) Ω := ι.toRingHom.toAlgebra
    ∀ {m z : ℕ} (w : Fin m → AdjoinRoot p), Algebra.adjoin K (Set.range w) = ⊤ →
    ∀ F : List (Formula K (Fin m)), relations w F →
    ∀ (basis : Module.Basis (Fin z) ℤ (𝓞 (AdjoinRoot p))) (v : Fin z → AdjoinRoot p),
    (∀ i, v i = (basis i : AdjoinRoot p)) →
    ∀ solve : Query (AdjoinRoot p) Empty → Bool,
    (∀ q, solve q = true ↔ Query.holds id q (Empty.elim : Empty → Ω)) →
    (∀ {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of (AdjoinRoot p))), emptyLogReference π) →
    {D : AtlasField K Ω machine.solver //
      (∃ h : D.L = AdjoinRoot p, ∀ x : D.L, D.omegaL.algebraMap x = ι (cast h x)) ∧ ∀ k : K, D.omegaL.algebraMap (D.extensions.algebraMap k) = algebraMap K Ω k} := by
  letI : Fact (Irreducible p) := ⟨seedIntegral_sound K p P hp good dv deg⟩
  letI : FiniteDimensional K (AdjoinRoot p) := (AdjoinRoot.powerBasis (Polynomial.ne_zero_of_natDegree_gt hp)).finite
  letI : NumberField (AdjoinRoot p) := NumberField.of_module_finite K _
  letI : Algebra (AdjoinRoot p) Ω := ι.toRingHom.toAlgebra
  intro m z w hw F hF basis v hv solve correct empty
  exact ⟨fieldOfBasis machine (AdjoinRoot p) w hw F hF basis v hv solve correct empty, ⟨rfl, fun _ => rfl⟩, ι.commutes⟩
#print axioms seedIntegralFieldOfBasis
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
