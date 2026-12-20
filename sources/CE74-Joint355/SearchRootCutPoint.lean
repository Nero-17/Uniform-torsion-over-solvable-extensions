import Q473Plus.Effect.CutPoint

namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily

set_option maxHeartbeats 4000000 in
theorem cut_occurs_coeff {K J : Type} [Field K] [Finite J]
    (E : Set (MvPolynomial J K)) (d m : ℕ)
    (h : (cutRanked E d).family.occurs m) :
    (coefficientFamily E d).occurs m := by
  change (cutFamily E d).occurs m at h
  obtain ⟨b, hb, ⟨pointsInCut⟩⟩ := h
  refine ⟨b ≫ cutBase E d, ⟨?_, Set.mem_univ _⟩, ?_⟩
  · rw [Category.assoc]
    exact hb.1
  · let inclusion : (cutFamily E d).points b ↪
        (coefficientFamily E d).points (b ≫ cutBase E d) := {
      toFun := fun x => ⟨x.val ≫ cutIncl E d, by
        rw [Category.assoc, cut_square, ← Category.assoc, x.property.1],
        cut_mem E d (x.val (IsLocalRing.closedPoint K))⟩
      inj' := by
        intro x y eq
        apply Subtype.ext
        apply (cancel_mono (cutIncl E d)).mp
        exact congrArg Subtype.val eq }
    exact ⟨pointsInCut.trans inclusion⟩

end Q473Plus.Effect.Degree
