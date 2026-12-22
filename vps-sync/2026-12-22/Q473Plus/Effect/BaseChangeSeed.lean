import Q473Plus.Effect.ShrinkPrincipal
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TensorProduct
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
variable {K L : Type} [Field K] [Field L] [Algebra K L] {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)

private theorem change_left {X Y Z : Scheme.{0}} {u v : X ⟶ Z} (g : Y ⟶ Z) (e : u = v) :
    (pullback.congrHom e (rfl : g = g)).hom ≫ pullback.fst _ _ = pullback.fst _ _ ∧
    (pullback.congrHom e (rfl : g = g)).hom ≫ pullback.snd _ _ = pullback.snd _ _ := by
  subst v
  simp [pullback.congrHom]

set_option maxHeartbeats 900000 in
theorem base_change_seed
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    (hf : f = Spec.map (CommRingCat.ofHom (algebraMap K L))) :
    ∃ c : Spec (CommRingCat.of (C.R ⊗[K] L)) ⟶ pullback (a.family.powers.q n ≫ a.family.t) f,
      IsOpenImmersion c ∧
      c ≫ pullback.fst _ f = Spec.map (CommRingCat.ofHom (algebraMap C.R (C.R ⊗[K] L))) ≫ C.chart ∧
      c ≫ pullback.snd _ f = Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : L →ₐ[K] C.R ⊗[K] L).toRingHom) := by
  subst f
  let π := a.family.powers.q n ≫ a.family.t
  let g := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let e := pullback.congrHom base.symm (rfl : g = g)
  let d := pullbackRightPullbackFstIso π g C.chart
  refine ⟨(pullbackSpecIso K C.R L).inv ≫ e.hom ≫ d.inv ≫ pullback.snd _ _,inferInstance,?_,?_⟩
  · simp only [Category.assoc,d,π,g,pullbackRightPullbackFstIso_inv_snd_fst]
    rw [← Category.assoc e.hom,show e.hom ≫ pullback.fst _ _ = _ from (change_left g base.symm).1,
      ← Category.assoc,pullbackSpecIso_inv_fst']
  · simp only [Category.assoc,d,π,g,pullbackRightPullbackFstIso_inv_snd_snd]
    rw [show e.hom ≫ pullback.snd _ _ = _ from (change_left g base.symm).2,pullbackSpecIso_inv_snd]
    rfl

set_option maxHeartbeats 1000000 in
theorem principal_base_change_seed
    (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
    (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    (hf : f = Spec.map (CommRingCat.ofHom (algebraMap K L)))
    [IrreducibleSpace ↥(pullback (a.family.powers.q n ≫ a.family.t) f)]
    {Y D T : Scheme.{0}} [Nonempty Y] [Nonempty D]
    (j : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (k : D ⟶ T) [IsOpenImmersion k] :
    ∃ (h : C.R ⊗[K] L) (u : Spec (CommRingCat.of (Localization.Away h)) ⟶ Y),
      h ≠ 0 ∧ IsDominant (u ≫ p) ∧ IsOpenImmersion (u ≫ j) ∧
      (u ≫ j) ≫ pullback.fst _ f = Spec.map (CommRingCat.ofHom
        ((algebraMap _ (Localization.Away h)).comp (algebraMap C.R (C.R ⊗[K] L)))) ≫ C.chart ∧
      (u ≫ j) ≫ pullback.snd _ f = Spec.map (CommRingCat.ofHom
        ((algebraMap _ (Localization.Away h)).comp
          (Algebra.TensorProduct.includeRight : L →ₐ[K] C.R ⊗[K] L).toRingHom)) ∧
      Set.range (u ≫ p) ⊆ Set.range k := by
  obtain ⟨c,oc,left,right⟩ := base_change_seed C base f hf
  obtain ⟨h,u,hn,dom,eq,sub⟩ := shrink_principal_lift c j p k
  refine ⟨h,u,hn,dom,?_,?_,?_,sub⟩
  · rw [eq]
    infer_instance
  · rw [eq,Category.assoc,left,← Category.assoc,← Spec.map_comp]
    rfl
  · rw [eq,Category.assoc,right,← Spec.map_comp]
    rfl
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
