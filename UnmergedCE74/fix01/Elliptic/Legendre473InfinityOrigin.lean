import Legendre473BaseLift
import Legendre473AddPair

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473.Legendre473

def rationalInfinity : Spec (CommRingCat.of ℚ) ⟶ legendreScheme :=
  Spec.map (CommRingCat.ofHom (infinityEval ℚ).toRingHom) ≫ legendreInr

theorem rationalInfinity_section : rationalInfinity ≫ legendreToBase = 𝟙 _ := by
  rw [rationalInfinity, Category.assoc, legendreInr_toBase, ← Spec.map_comp]
  have e : CommRingCat.ofHom (algebraMap ℚ (Chart true)) ≫
      CommRingCat.ofHom (infinityEval ℚ).toRingHom = 𝟙 (CommRingCat.of ℚ) := by
    ext r
    exact (infinityEval ℚ).commutes r
  rw [e, Spec.map_id]

def infinityOrigin : ⊤_ (Over (Spec (.of ℚ))) ⟶ Over.mk legendreToBase :=
  Over.homMk ((⊤_ (Over (Spec (.of ℚ)))).hom ≫ rationalInfinity)
    (by
      change (((⊤_ (Over (Spec (.of ℚ)))).hom ≫ rationalInfinity) ≫ legendreToBase) = _
      rw [Category.assoc, rationalInfinity_section, Category.comp_id])

theorem pair_zero_at_infinity
    (plus : Over.mk legendreToBase ⨯ Over.mk legendreToBase ⟶ Over.mk legendreToBase)
    (inv : Over.mk legendreToBase ⟶ Over.mk legendreToBase)
    (T : Over (Spec (.of ℚ))) :
    ((pairOperations plus inv infinityOrigin).zero T).left = T.hom ≫ rationalInfinity := by
  change (terminal.from T).left ≫ ((⊤_ (Over (Spec (.of ℚ)))).hom ≫ rationalInfinity) = _
  rw [← Category.assoc, Over.w]

end Q473.Legendre473

