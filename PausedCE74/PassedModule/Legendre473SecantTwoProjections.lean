import Legendre473ChartSecantFieldLift
import Legendre473ChartPairPullback

noncomputable section
namespace Q473.Legendre473
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem secantTwoProjections473 (b c : Bool) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ Spec (CommRingCat.of (Chart b)))
    (q : Spec (.of K) ⟶ Spec (CommRingCat.of (Chart c)))
    (h : p ≫ chartPairBase b = q ≫ chartPairBase c) :
    ∃ i, ∃ a : Spec (.of K) ⟶ (chartPairSecantCover b c).X i,
      (a ≫ (chartPairSecantCover b c).f i ≫ (chartPairIso b c).inv) ≫
        pullback.fst (chartPairBase b) (chartPairBase c) = p ∧
      (a ≫ (chartPairSecantCover b c).f i ≫ (chartPairIso b c).inv) ≫
        pullback.snd (chartPairBase b) (chartPairBase c) = q := by
  obtain ⟨i, a, ha⟩ := chartSecantFieldLift473 b c (K := K)
    (pullback.lift p q h ≫ (chartPairIso b c).hom)
  have eq : a ≫ (chartPairSecantCover b c).f i ≫ (chartPairIso b c).inv =
      pullback.lift p q h := by
    rw [← Category.assoc, ha, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact ⟨i, a, by rw [eq, pullback.lift_fst], by rw [eq, pullback.lift_snd]⟩

end Q473.Legendre473
