import s04_1240_2_hilbert_ops_torsion_points
import s04_1240_2_hilbert_kernel_translation

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.LocalLaws1240.Translation
noncomputable section

variable {A B S : Scheme.{0}} {p : A ⟶ S} {q : B ⟶ S}
    (G : Ops p) (H : Ops q) (φ : A ⟶ B) (hφ : φ ≫ q = p)

def pairMap (φ : A ⟶ B) (hφ : φ ≫ q = p) : pullback p p ⟶ pullback q q :=
  pullback.lift (pullback.fst p p ≫ φ) (pullback.snd p p ≫ φ) (by
    rw [Category.assoc, Category.assoc, hφ, pullback.condition])

set_option backward.isDefEq.respectTransparency false in
private theorem add_unit_image
    (lawsH : ∀ (T : Scheme.{0}) (t : T ⟶ S), Laws H t)
    (hadd : G.M ≫ φ = pairMap φ hφ ≫ H.M)
    {T : Scheme.{0}} (x y : T ⟶ A) (h : x ≫ p = y ≫ p)
    (hy : y ≫ φ = (x ≫ p) ≫ H.e) :
    (pullback.lift x y h ≫ G.M) ≫ φ = x ≫ φ := by
  let t := x ≫ p
  let a : Pt q t := ⟨x ≫ φ, by change (x ≫ φ) ≫ q = x ≫ p; rw [Category.assoc, hφ]⟩
  let b := unitPt H t
  have hl : pullback.lift x y h ≫ pairMap φ hφ =
      pullback.lift a.val b.val (a.property.trans b.property.symm) := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pairMap, pullback.lift_fst, pullback.lift_fst_assoc, a]
    · simp only [Category.assoc, pairMap, pullback.lift_snd, pullback.lift_snd_assoc]
      exact hy
  rw [Category.assoc, hadd, ← Category.assoc, hl]
  change (mul H a b).val = a.val
  have laws := lawsH T t
  exact congrArg Subtype.val ((laws.comm a b).trans (laws.left_unit a))

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem translation_equalizes
    (lawsG : ∀ (T : Scheme.{0}) (t : T ⟶ S), Laws G t)
    (lawsH : ∀ (T : Scheme.{0}) (t : T ⟶ S), Laws H t)
    (hadd : G.M ≫ φ = pairMap φ hφ ≫ H.M) (N : ℕ)
    (hker : pullback.fst (Torsion.m G N) G.e ≫ φ =
      pullback.snd (Torsion.m G N) G.e ≫ H.e) :
    pullback.fst (Torsion.m G N) (Torsion.m G N) ≫ φ =
      pullback.snd (Torsion.m G N) (Torsion.m G N) ≫ φ := by
  let m := Torsion.m G N
  let r := pullback.snd m G.e
  obtain ⟨e, _, hf, h, hs⟩ := kernelTranslation G lawsG N
  have hy : (pullback.snd p r ≫ pullback.fst m G.e) ≫ φ =
      (pullback.fst p r ≫ p) ≫ H.e := by
    rw [Category.assoc, hker, pullback.condition (f := p) (g := r), Category.assoc]
  apply (cancel_epi e.inv).mp
  rw [← Category.assoc, hf, ← Category.assoc e.inv, hs]
  exact (add_unit_image G H φ hφ lawsH hadd _ _ h hy).symm

end
end Q473.LocalLaws1240.Translation
