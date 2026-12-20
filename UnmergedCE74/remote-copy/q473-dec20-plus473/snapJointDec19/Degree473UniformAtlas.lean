import Degree473AffineMarked
import SearchExtend19Surj

open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.FiniteProof
open Project19 Atlas Atlas.Query
open Payload Leaf19 Degree SearchProgramRoot Extend19 Payload.GeometricFamily
open Payload.GeometricFamily.Ranked.ChildTags

set_option maxHeartbeats 1800000
theorem degree473_uniform_atlas {K : Type} [Field K] [NumberField K]
    {Y : Scheme.{0}} (U : Y.OpenCover.{0}) (q : Y ⟶ Spec (.of K))
    (H : FineHilbertRepresentation q) {r : U.I₀ → ℕ}
    (A : ∀ i, List (Formula K (Fin (r i))))
    (charts : ∀ i, U.X i ≅ Spec (.of (affineEquations (A i))))
    (base : ∀ i, (charts i).hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap K (affineEquations (A i)))) = U.f i ≫ q)
    (c : ℕ → K) (hc : Function.Surjective c) (D : ℕ) :
    ∃ E : ∀ i, List (EquationCode (Fin (r i))),
      (∀ i, (E i).map (decodeEquation c) = (A i).map (fun u => u.poly id)) ∧
      ∀ C : ℕ, (∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ D → ∀ (T : Type)
        (chart : (Σ i, points {p | p ∈ (E i).map (decodeEquation c)} L) → T),
        Function.Surjective chart → Finite T ∧ Nat.card T ≤ C) →
      ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
        Module.finrank K L ≤ D → ∀ (W : Type)
        (_ : W ↪ H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L)))),
        Finite W ∧ Nat.card W ≤ C := by
  classical
  let code (i : U.I₀) (u : Formula K (Fin (r i))) :=
    Classical.choose (encodeEquation c hc (u.poly id))
  let E := fun i => (A i).map (code i)
  have dec (i : U.I₀) : (E i).map (decodeEquation c) = (A i).map (fun u => u.poly id) := by
    dsimp only [E]
    rw [List.map_map]
    apply List.map_congr_left
    intro u _
    exact Classical.choose_spec (encodeEquation c hc (u.poly id))
  refine ⟨E, dec, ?_⟩
  intro C count L _ _ _ small W w
  exact degree473_affine_marked U q H A charts base c E dec count L small W w

#print axioms degree473_uniform_atlas
end Q473Plus.Effect.FiniteProof

