import Legendre473RefinedSpecOpen

noncomputable section
namespace Q473.Legendre473
open CategoryTheory AlgebraicGeometry

variable {L : Type} [Field L] [Algebra ℚ L]

private theorem refinedSpecProjection (d z : sumPairRing)
    (g : refinedSecondRing d z →ₐ[ℚ] L)
    (i : Chart false →ₐ[ℚ] sumPairRing) (p : Chart false →ₐ[ℚ] L)
    (h : ∀ a, g (refinedSecondMap d z (refinedFirstMap d (i a))) = p a) :
    Spec.map (CommRingCat.ofHom g.toRingHom) ≫
      (refinedSpecSecond d z ≫ refinedSpecFirst d) ≫
      Spec.map (CommRingCat.ofHom i.toRingHom) =
      Spec.map (CommRingCat.ofHom p.toRingHom) := by
  have e : g.comp (((refinedSecondMap d z).comp (refinedFirstMap d)).comp i) = p :=
    AlgHom.ext h
  rw [refinedSpecComposite, ← Spec.map_comp, ← Spec.map_comp]
  subst p
  rfl

theorem refinedSpecPointLift (p q : Chart false →ₐ[ℚ] L)
    (hd : ¬ refinedChartPairOn p q (algebraMap sumPairRing (Localization.Away inversePairDX)))
    (hs : ¬ refinedChartPairOn p q (algebraMap sumPairRing (Localization.Away sumPairDen))) :
    ∃ d z : sumPairRing,
      ((d = inversePairDelta ∧ z = inversePairDX) ∨
        (d = inversePairCubic ∧ z = sumPairDen)) ∧
      IsOpenImmersion (refinedSpecSecond d z ≫ refinedSpecFirst d) ∧
      ∃ g : refinedSecondRing d z →ₐ[ℚ] L,
        (Spec.map (CommRingCat.ofHom g.toRingHom) ≫
          (refinedSpecSecond d z ≫ refinedSpecFirst d) ≫
          Spec.map (CommRingCat.ofHom sumPairLeft.toRingHom) =
            Spec.map (CommRingCat.ofHom p.toRingHom)) ∧
        (Spec.map (CommRingCat.ofHom g.toRingHom) ≫
          (refinedSpecSecond d z ≫ refinedSpecFirst d) ≫
          Spec.map (CommRingCat.ofHom sumPairRight.toRingHom) =
            Spec.map (CommRingCat.ofHom q.toRingHom)) ∧
        (∃! u : L, g (refinedSecondMap d z (refinedFirstMap d d)) * u = 1) ∧
        (∃! v : L, g (refinedSecondMap d z (refinedNormalNum d z)) * v = 1) := by
  obtain ⟨d, z, hdz, g, ⟨hl, hr, hu, hv⟩, _⟩ := refinedDecodeUnits p q hd hs
  exact ⟨d, z, hdz, inferInstance, g,
    refinedSpecProjection d z g sumPairLeft p hl,
    refinedSpecProjection d z g sumPairRight q hr, hu, hv⟩

end Q473.Legendre473
