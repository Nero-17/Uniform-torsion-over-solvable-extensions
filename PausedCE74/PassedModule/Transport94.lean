import AffineProduct94
import AwayProduct90
import Restriction67

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
variable {S V : Scheme.{0}} [IsAffine S] [IsAffine V] {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₁" => (prod.fst : P ⟶ S)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem transport_chart94 (j : Fin m) (k : V ⟶ projective (Fin m))
    (hk : ⊤ ≤ k ⁻¹ᵁ coordOpen j)
    (u : S ⨯ V ⟶ P)
    (hu : ⊤ ≤ u ⁻¹ᵁ (π₂ ⁻¹ᵁ coordOpen j))
    (hl : u ≫ π₁ = prod.fst)
    (hr : u ≫ π₂ = prod.snd ≫ k)
    [IsIso (k.appLE (coordOpen j) ⊤ hk)]
    [IsIso (u.appLE (π₂ ⁻¹ᵁ coordOpen j) ⊤ hu)] :
    Function.Surjective (ambientEval26 (S := S) j) := by
  let b := asIso (k.appLE (coordOpen j) ⊤ hk)
  let t := asIso (u.appLE (π₂ ⁻¹ᵁ coordOpen j) ⊤ hu)
  have left : CommRingCat.ofHom (ambientCoeff26 (S := S) j) ≫ t.hom =
      (prod.fst : S ⨯ V ⟶ S).appTop := by
    change _ ≫ u.appLE _ _ hu = _
    rw [fst_restrict67, hl]
  have right : (π₂).app (coordOpen j) ≫ t.hom =
      b.hom ≫ (prod.snd : S ⨯ V ⟶ V).appTop := by
    change _ ≫ u.appLE _ _ hu = k.appLE _ _ hk ≫ _
    rw [snd_restrict67]
    have aux : ∀ (w : S ⨯ V ⟶ projective (Fin m)) (h : ⊤ ≤ w ⁻¹ᵁ coordOpen j),
        w = prod.snd ≫ k → w.appLE (coordOpen j) ⊤ h =
          k.appLE (coordOpen j) ⊤ hk ≫ (prod.snd : S ⨯ V ⟶ V).appTop := by
      intro w h hw
      subst w
      simp [Scheme.Hom.appLE, Scheme.Hom.appTop, Scheme.Hom.comp_app,
        Category.assoc, ← Functor.map_comp]
    exact aux (u ≫ π₂) hu hr
  apply away_product_surjective90 j (terminal.from S).appTop
    ((terminal.from V).appTop ≫ b.inv)
  apply (affine_product94 S V).of_iso (Iso.refl _) (Iso.refl _) b.symm t.symm
  · simp
  · simp
  · change _ ≫ t.inv = 𝟙 _ ≫ _
    rw [← left, Category.assoc, t.hom_inv_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · change _ ≫ t.inv = b.inv ≫ _
    rw [← cancel_mono t.hom, Category.assoc, t.inv_hom_id, Category.comp_id,
      Category.assoc, right, b.inv_hom_id_assoc]

end Cartier473
