import CadPolarCoverGlue

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Plus.Cad

theorem polar_affine_glue2970 {X Y : Scheme.{0}}
    (f : ∀ i, X.affineCover.X i ⟶ Y) (g : ∀ j, Y.affineCover.X j ⟶ X)
    (hf : ∀ i j, pullback.fst (X.affineCover.f i) (X.affineCover.f j) ≫ f i =
      pullback.snd (X.affineCover.f i) (X.affineCover.f j) ≫ f j)
    (hg : ∀ i j, pullback.fst (Y.affineCover.f i) (Y.affineCover.f j) ≫ g i =
      pullback.snd (Y.affineCover.f i) (Y.affineCover.f j) ≫ g j)
    (left : ∀ i, ∃ j, ∃ a : X.affineCover.X i ≅ Y.affineCover.X j,
      f i = a.hom ≫ Y.affineCover.f j ∧ g j = a.inv ≫ X.affineCover.f i)
    (right : ∀ j, ∃ i, ∃ a : X.affineCover.X i ≅ Y.affineCover.X j,
      f i = a.hom ≫ Y.affineCover.f j ∧ g j = a.inv ≫ X.affineCover.f i) :
    ∃! e : X ≅ Y, (∀ i, X.affineCover.f i ≫ e.hom = f i) ∧
      (∀ j, Y.affineCover.f j ≫ e.inv = g j) := by
  have hleft : ∀ i, ∃ j, ∃ a : X.affineCover.X i ⟶ Y.affineCover.X j,
      f i = a ≫ Y.affineCover.f j ∧ a ≫ g j = X.affineCover.f i := by
    intro i
    obtain ⟨j, a, h, k⟩ := left i
    exact ⟨j, a.hom, h, by simp [k]⟩
  have hright : ∀ j, ∃ i, ∃ a : Y.affineCover.X j ⟶ X.affineCover.X i,
      g j = a ≫ X.affineCover.f i ∧ a ≫ f i = Y.affineCover.f j := by
    intro j
    obtain ⟨i, a, h, k⟩ := right j
    exact ⟨i, a.inv, k, by simp [h]⟩
  obtain ⟨e, he, unique⟩ :=
    polar_cover_glue2970 X.affineCover Y.affineCover f g hf hg hleft hright
  refine ⟨e, ⟨he, ?_⟩, fun q hq => unique q hq.1⟩
  intro j
  obtain ⟨i, a, ha, hb⟩ := hright j
  rw [ha, ← hb, ← he i]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem polar_affine_equivariance2970 {X Y : Scheme.{0}}
    (σ : X ⟶ X) (τ : Y ⟶ Y) (e : X ≅ Y)
    (f : ∀ i, X.affineCover.X i ⟶ Y)
    (he : ∀ i, X.affineCover.f i ≫ e.hom = f i)
    (charts : ∀ i, ∃ j, ∃ a : X.affineCover.X i ⟶ X.affineCover.X j,
      X.affineCover.f i ≫ σ = a ≫ X.affineCover.f j ∧ a ≫ f j = f i ≫ τ) :
    σ ≫ e.hom = e.hom ≫ τ ∧ τ ≫ e.inv = e.inv ≫ σ := by
  have h : σ ≫ e.hom = e.hom ≫ τ := by
    apply X.affineCover.hom_ext
    intro i
    obtain ⟨j, a, hs, hc⟩ := charts i
    rw [← Category.assoc, hs, Category.assoc, he, hc, ← Category.assoc, he]
  refine ⟨h, ?_⟩
  apply (cancel_mono e.hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc]

end Q473Plus.Cad
