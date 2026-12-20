import AtlasCut
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
set_option maxHeartbeats 4600000

theorem atlasCutCharts {K I : Type} [Field K] [CharZero K] [Encodable K] [DecidableEq K]
    [Fintype I] {T : I → Type} [∀ i, Finite (T i)]
    (eqs : ∀ i, Set (MvPolynomial (T i) K)) (D : ℕ)
    (good : ∀ i e, 1 ≤ e → e ≤ D → (cutRanked (eqs i) e).family.FibreAt ℂ)
    (solvers : primeSolverReference) (citations : SchemeCitations) (ext : NormalizedExtension)
    (model : ∀ (d : Ranked K) (m : ℕ),
      GeometricallyIntegral d.family.π → SmoothOfRelativeDimension m d.family.π →
      ComplexPromised d → IsIntegral d.family.B → LocallyOfFiniteType d.family.t →
      0 < m → AtlasPowerMap d) :
    ∃ b : I → ℕ → ℕ,
      (∀ i e, 1 ≤ e → e ≤ D → Tree (cutRanked (eqs i) e) (b i e)) ∧
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ D → ∀ {Y : Type} (chart : (Σ i, points (eqs i) L) → Y),
        Function.Surjective chart → Finite Y ∧ Nat.card Y ≤ ∑ i, degreeMaximum D (b i) := by
  classical
  have each (i : I) (e : ℕ) : ∃ n, 1 ≤ e → e ≤ D → Tree (cutRanked (eqs i) e) n := by
    by_cases h : 1 ≤ e ∧ e ≤ D
    · obtain ⟨n,t,_⟩ := atlasRecursiveGeometry _ (atlasCut (eqs i) e (good i e h.1 h.2))
        solvers citations ext model
      exact ⟨n,fun _ _ => t⟩
    · exact ⟨0,fun he hd => (h ⟨he,hd⟩).elim⟩
  choose b hb using each
  refine ⟨b,hb,?_⟩
  intro L _ _ _ hd Y chart cover
  exact cut_degree_charts eqs D b (fun i e lo hi => (hb i e lo hi).sound) hd chart cover
#print axioms atlasCutCharts
end Q473Plus.Effect.Degree
