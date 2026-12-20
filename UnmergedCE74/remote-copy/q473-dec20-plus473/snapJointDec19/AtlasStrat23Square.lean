import AtlasStrat23Support

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload CategoryTheory AlgebraicGeometry MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {K B T : Type} [Field K]

theorem chart_closed_cut (E H : List (MvPolynomial (B ⊕ T) K))
    (g : MvPolynomial (B ⊕ T) K) :
    ∃ j : (chartFamily (E ++ H) g).X ⟶ (chartFamily E g).X,
      j ≫ (chartFamily E g).π = (chartFamily (E ++ H) g).π ∧
      (chartFamily (E ++ H) g).base ⊆ (chartFamily E g).base := by
  have sub : chartIdeal E g ≤ chartIdeal (E ++ H) g := by
    apply Ideal.span_mono
    apply Set.insert_subset_insert
    exact Set.image_mono (fun p hp => List.mem_append.mpr (Or.inl hp))
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor sub))
  have sq : j ≫ (chartFamily E g).π = (chartFamily (E ++ H) g).π := by
    let u (L : List (MvPolynomial (B ⊕ T) K)) :=
      ((Ideal.Quotient.mkₐ K (chartIdeal L g)).comp
        (rename (fun b : B => some (Sum.inl b)))).toRingHom
    change Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor sub)) ≫
      Spec.map (CommRingCat.ofHom (u E)) = Spec.map (CommRingCat.ofHom (u (E ++ H)))
    rw [← Spec.map_comp]
    rfl
  refine ⟨j,sq,closure_mono ?_⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨j x,congrArg (fun f : (chartFamily (E ++ H) g).X ⟶ (chartFamily E g).B =>
    f x) sq⟩

#print axioms chart_closed_cut
end Q473Plus.Effect.FiniteProof.Strat23Support
