import Legendre473RefinedDeltaNormalize

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

variable {L : Type} [Field L] [Algebra ℚ L]

theorem refinedSpecRecover (d z : sumPairRing)
    (g : refinedSecondRing d z →ₐ[ℚ] L)
    (i : Chart false →ₐ[ℚ] sumPairRing) (p : Chart false →ₐ[ℚ] L)
    (h : Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      (refinedSpecSecond d z ≫ refinedSpecFirst d) ≫
      Spec.map (CommRingCat.ofHom i.toRingHom) =
      Spec.map (CommRingCat.ofHom p.toRingHom)) :
    ∀ a, g (refinedSecondMap d z (refinedFirstMap d (i a))) = p a := by
  rw [refinedSpecComposite, ← Spec.map_comp, ← Spec.map_comp] at h
  have e : CommRingCat.ofHom
      (g.comp (((refinedSecondMap d z).comp (refinedFirstMap d)).comp i)).toRingHom =
      CommRingCat.ofHom p.toRingHom := by
    apply Quiver.Hom.op_inj
    apply Spec.map_injective
    exact h
  intro a
  exact congrArg (fun k : CommRingCat.of (Chart false) ⟶ CommRingCat.of L =>
    k.hom a) e

theorem refinedSpecEvalLift (p q : Chart false →ₐ[ℚ] L)
    (hd : ¬ refinedChartPairOn p q (algebraMap sumPairRing (Localization.Away inversePairDX)))
    (hs : ¬ refinedChartPairOn p q (algebraMap sumPairRing (Localization.Away sumPairDen))) :
    ∃ d z : sumPairRing,
      ((d = inversePairDelta ∧ z = inversePairDX) ∨
        (d = inversePairCubic ∧ z = sumPairDen)) ∧
      ∃ g : refinedSecondRing d z →ₐ[ℚ] L,
        (∀ a, g (refinedSecondMap d z (refinedFirstMap d (sumPairLeft a))) = p a) ∧
        (∀ a, g (refinedSecondMap d z (refinedFirstMap d (sumPairRight a))) = q a) ∧
        (∃! u : L, g (refinedSecondMap d z (refinedFirstMap d d)) * u = 1) ∧
        (∃! v : L, g (refinedSecondMap d z (refinedNormalNum d z)) * v = 1) := by
  obtain ⟨d, z, hdz, _, g, hl, hr, hu, hv⟩ := refinedSpecPointLift p q hd hs
  exact ⟨d, z, hdz, g, refinedSpecRecover d z g sumPairLeft p hl,
    refinedSpecRecover d z g sumPairRight q hr, hu, hv⟩

end Q473.Legendre473
