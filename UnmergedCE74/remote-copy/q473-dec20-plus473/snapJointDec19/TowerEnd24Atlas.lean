import HilbertAffineCover
import SearchExtend19Surj
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.FiniteProof
open Payload Atlas Extend19
open Degree Payload.GeometricFamily Payload.GeometricFamily.Ranked.ChildTags

theorem tower24_affine_cover {K : Type} [Field K] {Y : Scheme.{0}}
    (U : Y.OpenCover.{0}) (q : Y ⟶ Spec (.of K)) {r : U.I₀ → ℕ}
    (A : ∀ i, List (Formula K (Fin (r i))))
    (charts : ∀ i, U.X i ≅ Spec (.of (affineEquations (A i))))
    (base : ∀ i, (charts i).hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap K (affineEquations (A i)))) = U.f i ≫ q)
    (c : ℕ → K) (E : ∀ i, List (EquationCode (Fin (r i))))
    (compat : ∀ i, {p | p ∈ (E i).map (decodeEquation c)} = hilbertEquations (A i))
    (D : ℕ) (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    (_ : Module.finrank K L ≤ D) :
    ∃ chart : (Σ i, points {p | p ∈ (E i).map (decodeEquation c)} L) → markedPoints q L,
      Function.Surjective chart := by
  let rows : ∀ i, Set (MvPolynomial (Fin (r i)) K) :=
    fun i => {p | p ∈ (E i).map (decodeEquation c)}
  have eqRows : rows = (fun i => hilbertEquations (A i)) := funext compat
  let covered : (∀ i, Set (MvPolynomial (Fin (r i)) K)) → Prop :=
    fun S => ∃ chart : (Σ i, points (S i) L) → markedPoints q L,
      Function.Surjective chart
  exact (congrArg covered eqRows).mpr (hilbert_affine_cover U q A charts base L)

#print axioms tower24_affine_cover
end Q473Plus.Effect.FiniteProof
