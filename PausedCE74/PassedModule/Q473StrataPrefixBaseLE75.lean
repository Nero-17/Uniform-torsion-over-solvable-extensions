import Q473StrataClosedPrefixGood
import AtlasStrat23BaseDrop

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload CategoryTheory AlgebraicGeometry MvPolynomial Topology Strat22
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {K B T : Type} [Field K]

theorem chartPrefixBaseLE75 (E : List (MvPolynomial (B ⊕ T) K))
    (b g : MvPolynomial (B ⊕ T) K) (p : Good (chartFamily E g)) :
    (Strat22.size (chartFamily (b :: E) g)).2 ≤ (Strat22.size (chartFamily E g)).2 := by
  have child := chartPrefixGood24 E b g p
  have subI : chartIdeal E g ≤ chartIdeal (b :: E) g := by
    apply Ideal.span_mono
    apply Set.insert_subset_insert
    exact Set.image_mono (fun x hx => List.mem_cons.mpr (Or.inr hx))
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.factor subI))
  have sub : (chartFamily (b :: E) g).base ⊆ (chartFamily E g).base := by
    change closure (Set.range (chartFamily (b :: E) g).π) ⊆ closure (Set.range (chartFamily E g).π)
    apply closure_mono
    rintro _ ⟨x,rfl⟩
    exact ⟨j x,rfl⟩
  let i := Set.inclusion (closure_mono sub)
  have hi : IsInducing i := by
    apply IsInducing.subtypeVal.of_comp_iff.mp
    exact IsInducing.subtypeVal
  obtain ⟨⟨A,r,d,bd,fd⟩,e,ha,rank⟩ := attained p
  change A = chartFamily E g at e
  subst A
  apply base_reweight child
  apply lt_of_le_of_lt hi.topologicalKrullDim_le
  rw [← rank]
  exact ha.dim

theorem chartInsertBaseLE75 (E : List (MvPolynomial (B ⊕ T) K))
    (q b g : MvPolynomial (B ⊕ T) K) (p : Good (chartFamily (q :: E) g)) :
    (Strat22.size (chartFamily (q :: b :: E) g)).2 ≤
      (Strat22.size (chartFamily (q :: E) g)).2 := by
  have eq : chartIdeal (q :: b :: E) g = chartIdeal (b :: q :: E) g := by
    apply le_antisymm <;> apply Ideal.span_mono <;> apply Set.insert_subset_insert <;>
      apply Set.image_mono <;> intro a ha <;> simp only [Set.mem_setOf_eq, List.mem_cons] at ha ⊢ <;> tauto
  let realize (I : Ideal (MvPolynomial (Option (B ⊕ T)) K)) : GeometricFamily K :=
    let j : MvPolynomial B K →ₐ[K] (MvPolynomial (Option (B ⊕ T)) K ⧸ I) :=
      (Ideal.Quotient.mkₐ K _).comp (rename (fun i => some (Sum.inl i)))
    let π := Spec.map (CommRingCat.ofHom j.toRingHom)
    ⟨Spec (CommRingCat.of (MvPolynomial (Option (B ⊕ T)) K ⧸ I)),
      Spec (CommRingCat.of (MvPolynomial B K)), π,
      Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial B K))),
      closure (Set.range π), Set.univ⟩
  have same : chartFamily (q :: b :: E) g = chartFamily (b :: q :: E) g :=
    congrArg realize eq
  rw [same]
  exact chartPrefixBaseLE75 (q :: E) b g p

end Q473Plus.Effect.FiniteProof.Strat23Support

