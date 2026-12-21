import StandardGlue135
import OverlapCriterion142
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473
set_option backward.isDefEq.respectTransparency false in
theorem standardActual142 {X D S : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι)
    [IsClosedImmersion d] [IsClosedImmersion i] (N : ℕ) :
    let I := d.ker
    let n := 2 * N
    let U := fun j => cover06 i (standard_open09 S j)
    let Y := (I ^ n).subscheme
    let V := fun j => (I ^ n).subschemeι ⁻¹ᵁ (U j).1
    let f := (I ^ n).subschemeι
    ∀ (z : Γ(X,⊤)) (a : ∀ j, Γ(X,(U j).1)),
      (∀ j, a j - (X.presheaf.map (homOfLE (show (U j).1 ≤ ⊤ from le_top)).op).hom z ∈
        (I.ideal (U j)) ^ n) →
      ∃! w : Γ(Y,⊤), ∀ j, (Y.presheaf.map (homOfLE (show V j ≤ ⊤ from le_top)).op).hom w =
        (f.appLE (U j).1 (V j) le_rfl).hom (a j) := by
  intro I n U Y V f z a ha
  obtain ⟨e, he, glue⟩ := standardGlue135 d i N
  let s := fun j => Ideal.Quotient.mk ((I.ideal (U j)) ^ n) (a j)
  have eq : ∀ j, e j (s j) = (f.appLE (U j).1 (V j) le_rfl).hom (a j) := by
    intro j
    rw [fullInverse126]
    exact he j (a j)
  have hz : ∀ j, (Y.presheaf.map (homOfLE (show V j ≤ ⊤ from le_top)).op).hom
      ((f.app ⊤).hom z) = e j (s j) := by
    intro j
    have h := globalPull142 f (U j).1 z
    rw [fullInverse126] at h
    refine h.trans ?_
    rw [← he j]
    exact congrArg (e j) (Ideal.Quotient.eq.mpr (ha j)).symm
  have compat : ∀ j k,
      (Y.presheaf.map (homOfLE (show V j ⊓ V k ≤ V j from inf_le_left)).op).hom (e j (s j)) =
      (Y.presheaf.map (homOfLE (show V j ⊓ V k ≤ V k from inf_le_right)).op).hom (e k (s k)) := by
    intro j k
    rw [← hz j, ← hz k]
    have c : Y.presheaf.map (homOfLE (show V j ≤ ⊤ from le_top)).op ≫
        Y.presheaf.map (homOfLE (show V j ⊓ V k ≤ V j from inf_le_left)).op =
        Y.presheaf.map (homOfLE (show V k ≤ ⊤ from le_top)).op ≫
        Y.presheaf.map (homOfLE (show V j ⊓ V k ≤ V k from inf_le_right)).op := by
      rw [← Y.presheaf.map_comp, ← Y.presheaf.map_comp]
      rfl
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom c) ((f.app ⊤).hom z)
  obtain ⟨w,hw,uniq⟩ := glue s compat
  exact ⟨w, fun j => (hw j).trans (eq j), fun u hu => uniq u (fun j => (hu j).trans (eq j).symm)⟩
end Cartier473
