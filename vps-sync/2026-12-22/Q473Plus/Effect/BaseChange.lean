import Q473Plus.Effect.FieldSearch
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option maxHeartbeats 1000000
theorem seedBaseChange {K L M : Type} [Field K] [Field L] [Field M]
    [Algebra K L] [Algebra K M] (a : L ≃ₐ[K] M)
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of K)) :
    ∃ u : Spec (CommRingCat.of M) ≅ Spec (CommRingCat.of L),
      u.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) =
        Spec.map (CommRingCat.ofHom (algebraMap K M)) ∧
      ∃ v : pullback f (Spec.map (CommRingCat.ofHom (algebraMap K M))) ≅
          pullback f (Spec.map (CommRingCat.ofHom (algebraMap K L))),
        v.hom ≫ pullback.snd _ _ = pullback.snd _ _ ≫ u.hom ∧
        v.hom ≫ pullback.fst _ _ = pullback.fst _ _ := by
  let i : CommRingCat.of L ≅ CommRingCat.of M := ⟨CommRingCat.ofHom a.toRingEquiv.toRingHom, CommRingCat.ofHom a.symm.toRingEquiv.toRingHom, by ext x; exact a.symm_apply_apply x, by ext x; exact a.apply_symm_apply x⟩
  let u := Scheme.Spec.mapIso i.op
  have h : u.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K M)) := by
    change Spec.map (CommRingCat.ofHom a.toRingEquiv.toRingHom) ≫ _ = _
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact a.commutes x
  let l := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let m := Spec.map (CommRingCat.ofHom (algebraMap K M))
  have h' : u.inv ≫ m = l := by rw [← show u.hom ≫ l = m from h, Iso.inv_hom_id_assoc]
  let g : pullback f m ⟶ pullback f l :=
    pullback.lift (pullback.fst f m) (pullback.snd f m ≫ u.hom)
      (by rw [Category.assoc, show u.hom ≫ l = m from h, pullback.condition])
  let k : pullback f l ⟶ pullback f m :=
    pullback.lift (pullback.fst f l) (pullback.snd f l ≫ u.inv)
      (by rw [Category.assoc, h', pullback.condition])
  have gk : g ≫ k = 𝟙 _ := by apply pullback.hom_ext <;> simp [g,k]
  have kg : k ≫ g = 𝟙 _ := by apply pullback.hom_ext <;> simp [g,k]
  exact ⟨u,h,⟨g,k,gk,kg⟩,pullback.lift_snd _ _ _,pullback.lift_fst _ _ _⟩
#print axioms seedBaseChange
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
