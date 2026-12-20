import HilbertAffineCover
import TowerEnd24Count

open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.FiniteProof
open Project19 Atlas Atlas.Query
open Payload Leaf19 Degree SearchProgramRoot Extend19 Payload.GeometricFamily
open Payload.GeometricFamily.Ranked.ChildTags

set_option maxHeartbeats 1500000
theorem degree473_affine_marked {K : Type} [Field K] [NumberField K]
    {Y : Scheme.{0}} (U : Y.OpenCover.{0}) (q : Y ⟶ Spec (.of K))
    (H : FineHilbertRepresentation q) {r : U.I₀ → ℕ}
    (A : ∀ i, List (Formula K (Fin (r i))))
    (charts : ∀ i, U.X i ≅ Spec (.of (affineEquations (A i))))
    (base : ∀ i, (charts i).hom ≫ Spec.map (CommRingCat.ofHom
      (algebraMap K (affineEquations (A i)))) = U.f i ≫ q)
    (c : ℕ → K) (E : ∀ i, List (EquationCode (Fin (r i))))
    (decode : ∀ i, (E i).map (decodeEquation c) =
      (A i).map (fun u => u.poly id))
    {D C : ℕ}
    (count : ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L],
      Module.finrank K L ≤ D → ∀ (T : Type)
      (chart : (Σ i, points {p | p ∈ (E i).map (decodeEquation c)} L) → T),
      Function.Surjective chart → Finite T ∧ Nat.card T ≤ C)
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    (small : Module.finrank K L ≤ D) (W : Type)
    (w : W ↪ H.Family (Spec.map (CommRingCat.ofHom (algebraMap K L)))) :
    Finite W ∧ Nat.card W ≤ C := by
  have he : ∀ i, {p | p ∈ (E i).map (decodeEquation c)} = hilbertEquations (A i) := by
    intro i
    rw [decode i]
    ext p
    simp only [Set.mem_setOf_eq, List.mem_map, hilbertEquations, Set.mem_image]
  have atlas : ∃ chart : (Σ i, points {p | p ∈ (E i).map (decodeEquation c)} L) →
        markedPoints q L, Function.Surjective chart := by
    have eq : (fun i => points {p | p ∈ (E i).map (decodeEquation c)} L) =
        (fun i => points (hilbertEquations (A i)) L) := by
      funext i
      exact congrArg (fun S => points S L) (he i)
    exact Eq.mpr (congrArg (fun B : U.I₀ → Type =>
      ∃ chart : (Σ i, B i) → markedPoints q L, Function.Surjective chart) eq)
      (hilbert_affine_cover U q A charts base L)
  obtain ⟨chart, onto⟩ := atlas
  obtain ⟨hf, hc⟩ := count L small (markedPoints q L) chart onto
  let j : W ↪ markedPoints q L :=
    w.trans (H.classify (Spec.map (CommRingCat.ofHom (algebraMap K L)))).toEmbedding
  haveI := hf
  exact ⟨Finite.of_injective j j.injective, (Nat.card_le_card_of_injective j j.injective).trans hc⟩

#print axioms degree473_affine_marked
end Q473Plus.Effect.FiniteProof


