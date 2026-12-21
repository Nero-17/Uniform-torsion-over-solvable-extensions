import Legendre473RefinedSpecEquivalence

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry
variable {L : Type} [Field L] [Algebra ℚ L]

theorem refinedSpecUnique473 (p q : Chart false →ₐ[ℚ] L)
    (hd : ¬ refinedChartPairOn p q (refinedAwayMap473 inversePairDX))
    (hs : ¬ refinedChartPairOn p q (refinedAwayMap473 sumPairDen)) :
    ∃ d z : sumPairRing,
      ((d = inversePairDelta ∧ z = inversePairDX) ∨
       (d = inversePairCubic ∧ z = sumPairDen)) ∧
      ∃! g : refinedSecondRing d z →ₐ[ℚ] L,
        (Spec.map (CommRingCat.ofHom g.toRingHom) ≫
          (refinedSpecSecond d z ≫ refinedSpecFirst d) ≫
          Spec.map (CommRingCat.ofHom sumPairLeft.toRingHom) =
            Spec.map (CommRingCat.ofHom p.toRingHom)) ∧
        (Spec.map (CommRingCat.ofHom g.toRingHom) ≫
          (refinedSpecSecond d z ≫ refinedSpecFirst d) ≫
          Spec.map (CommRingCat.ofHom sumPairRight.toRingHom) =
            Spec.map (CommRingCat.ofHom q.toRingHom)) := by
  obtain ⟨d,z,h,g,⟨hl,hr⟩,unique⟩ := refinedInverseBranchesUnique p q hd hs
  refine ⟨d,z,h,g,⟨?_,?_⟩,?_⟩
  · exact (refinedSpecEquivalence473 d z g sumPairLeft p).mpr (AlgHom.ext hl)
  · exact (refinedSpecEquivalence473 d z g sumPairRight q).mpr (AlgHom.ext hr)
  · intro k hk
    exact unique k ⟨refinedSpecRecover d z k sumPairLeft p hk.1,
      refinedSpecRecover d z k sumPairRight q hk.2⟩

end Q473.Legendre473
