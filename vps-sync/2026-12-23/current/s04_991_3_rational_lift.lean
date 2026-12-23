import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Q473.CE74.Conjugates991
universe u

theorem rational_lift {k K : Type u} [Field k] [Field K]
    (i : Spec (.of K) ⟶ Spec (.of k))
    {B Y : Scheme.{u}} (π : B ⟶ Spec (.of k))
    (πY : Y ⟶ Spec (.of K))
    (D : (pullback π i).Opens) (f : D.toScheme ⟶ Y)
    (hf : f ≫ πY = D.ι ≫ pullback.snd π i)
    (E : Set Y)
    (hE : ∀ y : Spec (.of K) ⟶ Y, y ≫ πY = 𝟙 _ →
      y (IsLocalRing.closedPoint K) ∈ E) :
    ∀ b ∈ {b : B | ∃ p : Spec (.of k) ⟶ B, p ≫ π = 𝟙 _ ∧
      p (IsLocalRing.closedPoint k) = b},
      ∃ x : (pullback π i : Scheme.{u}), pullback.fst π i x = b ∧
        ∀ h : x ∈ D, f ⟨x, h⟩ ∈ E := by
  rintro b ⟨p, hp, rfl⟩
  let t : Spec (.of K) ⟶ pullback π i :=
    pullback.lift (i ≫ p) (𝟙 _) (by rw [Category.assoc, hp, Category.comp_id, Category.id_comp])
  have ht : t ≫ pullback.fst π i = i ≫ p := pullback.lift_fst _ _ _
  have hs : t ≫ pullback.snd π i = 𝟙 _ := pullback.lift_snd _ _ _
  let z : Spec (.of K) := IsLocalRing.closedPoint K
  refine ⟨t z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, ht, Scheme.Hom.comp_apply]
    exact congrArg (fun a => p a) (Subsingleton.elim (i z) (IsLocalRing.closedPoint k))
  · intro h
    have hr : Set.range t ⊆ Set.range D.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨a, rfl⟩
      rw [Subsingleton.elim a z]
      exact h
    let g := IsOpenImmersion.lift D.ι t hr
    have hg : g ≫ D.ι = t := IsOpenImmersion.lift_fac _ _ _
    have hy : (g ≫ f) ≫ πY = 𝟙 _ := by
      rw [Category.assoc, hf, ← Category.assoc, hg, hs]
    have he : g z = (⟨t z, h⟩ : D) := by
      apply Subtype.ext
      change D.ι (g z) = t z
      rw [← Scheme.Hom.comp_apply, hg]
    have hyE : f (g z) ∈ E := hE (g ≫ f) hy
    rw [he] at hyE
    exact hyE

end Q473.CE74.Conjugates991
