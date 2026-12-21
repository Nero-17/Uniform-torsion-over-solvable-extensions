import SamplesCoefficientOrder52
import SearchRootCutPoint
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily

set_option maxHeartbeats 4000000 in
theorem cut_ordered_coordinates65 {K J : Type} [Field K] [Finite J]
    (E : Set (MvPolynomial J K)) (d : ℕ)
    (b : Spec (CommRingCat.of K) ⟶ (cutFamily E d).B)
    (hb : (cutFamily E d).valid b) :
    ∃ (a : Fin d → K) (rows : (cutFamily E d).points b ↪ coefficientFibre E d a),
    ∀ {m : ℕ} (points : Fin m ↪ (cutFamily E d).points b)
      (pool : Finset (Fin m)) {l : ℕ} (u : Fin l → ↥pool),
      ∃ xs : List (J × Fin d → K), xs.length = l ∧
        xs = List.ofFn (fun i => (rows (points (u i).val)).val) ∧
        (∀ x ∈ xs, ∃ y : coefficientFibre E d a, y.val = x) ∧
        ∀ i j, (rows (points (u i).val)).val = (rows (points (u j).val)).val ↔
          u i = u j := by
  have valid : (coefficientFamily E d).valid (b ≫ cutBase E d) := by
    refine ⟨?_, Set.mem_univ _⟩
    rw [Category.assoc]
    exact hb.1
  let inclusion : (cutFamily E d).points b ↪
      (coefficientFamily E d).points (b ≫ cutBase E d) := {
    toFun := fun x => ⟨x.val ≫ cutIncl E d, by
      rw [Category.assoc, cut_square, ← Category.assoc, x.property.1],
      cut_mem E d (x.val (IsLocalRing.closedPoint K))⟩
    inj' := by
      intro x y eq
      apply Subtype.ext
      apply (cancel_mono (cutIncl E d)).mp
      exact congrArg Subtype.val eq }
  obtain ⟨a, encode, ordered⟩ := coefficient_ordered_coordinates E d _ valid
  refine ⟨a, inclusion.trans encode, ?_⟩
  intro m points pool l u
  exact ordered (points.trans inclusion) pool u

#print axioms cut_ordered_coordinates65
end Q473Plus.Effect.Degree
