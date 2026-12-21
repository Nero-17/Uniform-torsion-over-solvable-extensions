import Q473StrataActualInner

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial CategoryTheory Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem chartInnerInducing72 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (b q g : MvPolynomial (B ⊕ T) K) :
    ∃ j : (chartFamily (b :: E) (q*g)).X ⟶ (chartFamily E g).X,
      IsInducing j ∧ j ≫ (chartFamily E g).π = (chartFamily (b :: E) (q*g)).π := by
  have sub : chartIdeal E (q*g) ≤ chartIdeal (b :: E) (q*g) := by
    apply Ideal.span_mono
    apply Set.insert_subset_insert
    exact Set.image_mono (fun x hx => List.mem_cons.mpr (Or.inr hx))
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor sub))
  have surj : Function.Surjective (Ideal.Quotient.factor sub) := by
    intro y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk _ a,rfl⟩
  letI : IsClosedImmersion i :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.factor sub)) surj
  let j := Spec.map (CommRingCat.ofHom (chartOpenMap24 E q g).toRingHom)
  letI : IsOpenImmersion j := chartOpenImmersion24 E q g
  refine ⟨i ≫ j, j.isOpenEmbedding.isEmbedding.isInducing.comp
    i.isClosedEmbedding.isEmbedding.isInducing, ?_⟩
  have sq : j ≫ (chartFamily E g).π = (chartFamily E (q*g)).π :=
    chartOpenMapSquare24 E q g
  rw [Category.assoc, sq]
  let u (A : List (MvPolynomial (B ⊕ T) K)) :=
    ((Ideal.Quotient.mkₐ K (chartIdeal A (q*g))).comp
      (rename (fun k : B => some (Sum.inl k)))).toRingHom
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor sub)) ≫
    Spec.map (CommRingCat.ofHom (u E)) = Spec.map (CommRingCat.ofHom (u (b :: E)))
  rw [← Spec.map_comp]
  rfl

#print axioms chartInnerInducing72
end Q473Plus.Effect.FiniteProof.Strat23Support
