import JoinStandard26
import Cover25

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473

theorem subring_pushout58 {Z A B R : CommRingCat.{0}}
    {f : Z ⟶ A} {g : Z ⟶ B} {u : A ⟶ R} {v : B ⟶ R}
    (h : IsPushout f g u v) (T : Subring R)
    (hu : ∀ a, u a ∈ T) (hv : ∀ b, v b ∈ T) : T = ⊤ := by
  let l : A ⟶ CommRingCat.of T := CommRingCat.ofHom (u.hom.codRestrict T hu)
  let r : B ⟶ CommRingCat.of T := CommRingCat.ofHom (v.hom.codRestrict T hv)
  let incl : CommRingCat.of T ⟶ R := CommRingCat.ofHom T.subtype
  have hw : f ≫ l = g ≫ r := by
    ext z
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h.w) z
  have hd : h.desc l r hw ≫ incl = 𝟙 R := by
    apply h.hom_ext
    · rw [← Category.assoc, h.inl_desc, Category.comp_id]
      rfl
    · rw [← Category.assoc, h.inr_desc, Category.comp_id]
      rfl
  apply top_unique
  intro x _
  have he : (h.desc l r hw x : R) = x :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hd) x
  rw [← he]
  exact (h.desc l r hw x).property

variable {S : Scheme.{0}} {m : ℕ}
local notation "P" => S ⨯ projective (Fin m)
local notation "π₂" => (prod.snd : P ⟶ projective (Fin m))

theorem ambient_pushout58 (j : Fin m)
    {Z : CommRingCat.{0}} (f : Z ⟶ Γ(S, ⊤)) (g : Z ⟶ Γ(projective (Fin m), coordOpen j))
    (push : IsPushout f g (CommRingCat.ofHom (ambientCoeff26 (S := S) j))
      ((π₂).app (coordOpen j)))
    (generate : Algebra.adjoin ℤ (Set.range (fun k : Fin m => coordRatio k j)) = ⊤) :
    Function.Surjective (ambientEval26 (S := S) j) := by
  let T := (ambientEval26 (S := S) j).range
  have h : T = ⊤ := by
    apply subring_pushout58 push
    · intro a
      exact ⟨MvPolynomial.C a, by simp [ambientEval26]⟩
    · intro b
      have hb : b ∈ Algebra.adjoin ℤ (Set.range (fun k : Fin m => coordRatio k j)) := by
        rw [generate]
        trivial
      change ((π₂).app (coordOpen j)).hom b ∈ T
      induction hb using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨k, rfl⟩ := hx
        by_cases hk : k = j
        · subst k
          change ((π₂).app (coordOpen j)).hom (coordRatio j j) ∈ T
          rw [coord_pivot25, map_one]
          exact T.one_mem
        · refine ⟨MvPolynomial.X ⟨k, hk⟩, ?_⟩
          simp [ambientEval26, linear07_coord]
      | algebraMap n =>
        simpa using T.intCast_mem n
      | add x y _ _ hx hy =>
        rw [map_add]
        exact T.add_mem hx hy
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact T.mul_mem hx hy
  intro x
  change x ∈ T
  rw [h]
  trivial

end Cartier473
