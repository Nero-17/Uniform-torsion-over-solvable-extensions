import SearchRootCutPoint
import SearchRootCoordinates

namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily

set_option maxHeartbeats 4000000 in
theorem polarCutPoint295 {K J : Type} [Field K] [Finite J]
    (E : Set (MvPolynomial J K)) (d : ℕ)
    (b : Spec (CommRingCat.of K) ⟶ (cutFamily E d).B)
    (hb : (cutFamily E d).valid b) :
    ∃ a : Fin d → K, Nonempty ((cutFamily E d).points b ↪ coefficientFibre E d a) := by
  have valid : (coefficientFamily E d).valid (b ≫ cutBase E d) := by
    refine ⟨?_, Set.mem_univ _⟩
    rw [Category.assoc]
    exact hb.1
  obtain ⟨a,⟨coordinates⟩⟩ := coefficient_coordinates E d (b ≫ cutBase E d) valid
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
  exact ⟨a,⟨inclusion.trans coordinates⟩⟩

#print axioms polarCutPoint295
end Q473Plus.Effect.Degree
