import Q473Plus.Effect.IntegralChart
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section

theorem pushout_mem {A B C D : CommRingCat.{0}} {f : A ⟶ B} {g : A ⟶ C}
    {u : B ⟶ D} {v : C ⟶ D} (p : IsPushout f g u v)
    (R : Subring D) (hu : ∀ b, u b ∈ R) (hv : ∀ c, v c ∈ R) (x : D) : x ∈ R := by
  let a : B ⟶ CommRingCat.of R := CommRingCat.ofHom (u.hom.codRestrict R hu)
  let b : C ⟶ CommRingCat.of R := CommRingCat.ofHom (v.hom.codRestrict R hv)
  have w : f ≫ a = g ≫ b := by
    ext z
    exact ConcreteCategory.congr_hom p.w z
  let m := p.desc a b w
  let i : CommRingCat.of R ⟶ D := CommRingCat.ofHom R.subtype
  have e : m ≫ i = 𝟙 D := by
    apply p.hom_ext
    · rw [← Category.assoc,Category.comp_id]
      unfold m
      rw [p.inl_desc]
      rfl
    · rw [← Category.assoc,Category.comp_id]
      unfold m
      rw [p.inr_desc]
      rfl
  have h : (m x : D) = x := ConcreteCategory.congr_hom e x
  exact h ▸ (m x).property
end
end Q473Plus.Effect.Payload
