import Q473Plus.Effect.BaseChangeSeed
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TensorProduct
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
noncomputable section
variable {K L R : Type} [Field K] [Field L] [CommRing R] [Algebra K R] [Algebra K L]

@[instance_reducible] def awayRightAlgebra (h : R ⊗[K] L) : Algebra L (Localization.Away h) :=
  ((algebraMap _ (Localization.Away h)).comp
    (Algebra.TensorProduct.includeRight : L →ₐ[K] R ⊗[K] L).toRingHom).toAlgebra

def awayLeftMap (h : R ⊗[K] L) : R →ₐ[K] Localization.Away h :=
  (IsScalarTower.toAlgHom K (R ⊗[K] L) (Localization.Away h)).comp
    Algebra.TensorProduct.includeLeft

theorem awayRight_tower (h : R ⊗[K] L) :
    letI := awayRightAlgebra h
    IsScalarTower K L (Localization.Away h) := by
  let := awayRightAlgebra h
  apply IsScalarTower.of_algebraMap_eq
  intro x
  rw [IsScalarTower.algebraMap_apply K (R ⊗[K] L) (Localization.Away h)]
  exact congrArg (algebraMap (R ⊗[K] L) (Localization.Away h))
    ((Algebra.TensorProduct.includeRight : L →ₐ[K] R ⊗[K] L).commutes x).symm

variable {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)
  (base : C.chart ≫ (a.family.powers.q n ≫ a.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap K C.R)))
  (f : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
  (hf : f = Spec.map (CommRingCat.ofHom (algebraMap K L)))

include base hf in
theorem away_seed_exists (h : C.R ⊗[K] L) :
    letI := awayRightAlgebra h
    ∃ c : Spec (CommRingCat.of (Localization.Away h)) ⟶ pullback (a.family.powers.q n ≫ a.family.t) f,
      IsOpenImmersion c ∧
      c ≫ pullback.fst _ f = Spec.map (CommRingCat.ofHom (awayLeftMap h).toRingHom) ≫ C.chart ∧
      c ≫ pullback.snd _ f = Spec.map (CommRingCat.ofHom (algebraMap L (Localization.Away h))) := by
  obtain ⟨c,oc,left,right⟩ := base_change_seed C base f hf
  refine ⟨Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away h))) ≫ c,inferInstance,?_,?_⟩
  · rw [Category.assoc,left,← Category.assoc,← Spec.map_comp]
    rfl
  · rw [Category.assoc,right,← Spec.map_comp]
    rfl

def fixedSeedMap (h : C.R ⊗[K] L) :=
  letI := awayRightAlgebra h
  pullback.lift (Spec.map (CommRingCat.ofHom (awayLeftMap h).toRingHom) ≫ C.chart)
    (Spec.map (CommRingCat.ofHom (algebraMap L (Localization.Away h)))) (f := a.family.powers.q n ≫ a.family.t)
    (g := f) (by
      obtain ⟨c,_,hl,hr⟩ := away_seed_exists C base f hf h
      rw [← hl,← hr,Category.assoc,Category.assoc,pullback.condition])

theorem fixedSeedMap_spec (h : C.R ⊗[K] L) :
    letI := awayRightAlgebra h
    IsOpenImmersion (fixedSeedMap C base f hf h) ∧
      fixedSeedMap C base f hf h ≫ pullback.fst _ f =
        Spec.map (CommRingCat.ofHom (awayLeftMap h).toRingHom) ≫ C.chart ∧
      fixedSeedMap C base f hf h ≫ pullback.snd _ f =
        Spec.map (CommRingCat.ofHom (algebraMap L (Localization.Away h))) :=
  by
    obtain ⟨c,hc,hl,hr⟩ := away_seed_exists C base f hf h
    have eq : fixedSeedMap C base f hf h = c := by
      apply pullback.hom_ext
      · rw [fixedSeedMap,pullback.lift_fst,hl]
      · rw [fixedSeedMap,pullback.lift_snd,hr]
    rw [eq]
    exact ⟨hc,hl,hr⟩
set_option maxHeartbeats 1100000 in
include base hf in
theorem fixed_seed_dominant
    [IrreducibleSpace ↥(pullback (a.family.powers.q n ≫ a.family.t) f)]
    {Y T : Scheme.{0}} [Nonempty Y]
    (j : Y ⟶ pullback (a.family.powers.q n ≫ a.family.t) f) [IsOpenImmersion j]
    (p : Y ⟶ T) [IsDominant p] (t : T ⟶ Spec (CommRingCat.of L))
    (compat : p ≫ t = j ≫ pullback.snd _ f)
    {D : Type} [CommRing D] [Algebra L D] [Nontrivial D]
    (k : Spec (CommRingCat.of D) ⟶ T) [IsOpenImmersion k]
    (baseT : k ≫ t = Spec.map (CommRingCat.ofHom (algebraMap L D))) :
    ∃ h : C.R ⊗[K] L, letI := awayRightAlgebra h
      ∃ σ : D →ₐ[L] Localization.Away h, h ≠ 0 ∧
        IsDominant (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k) ∧
        (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k) ≫ t =
          fixedSeedMap C base f hf h ≫ pullback.snd _ f := by
  obtain ⟨h,u,hn,dom,_,_,right,sub⟩ := principal_base_change_seed C base f hf j p k
  let := awayRightAlgebra h
  let v := IsOpenImmersion.lift k (u ≫ p) sub
  have fac : v ≫ k = u ≫ p := IsOpenImmersion.lift_fac _ _ _
  have eq : (u ≫ p) ≫ t = Spec.map (CommRingCat.ofHom (algebraMap L (Localization.Away h))) := by
    rw [Category.assoc,compat,← Category.assoc,right]
  have e : CommRingCat.ofHom (algebraMap L D) ≫ Spec.preimage v =
      CommRingCat.ofHom (algebraMap L (Localization.Away h)) := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage,← baseT,← Category.assoc,fac,eq]
  let σ : D →ₐ[L] Localization.Away h :=
    ⟨(Spec.preimage v).hom,fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) x⟩
  have es : Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ k = u ≫ p := by
    change Spec.map (Spec.preimage v) ≫ k = _
    rw [Spec.map_preimage,fac]
  refine ⟨h,σ,hn,?_,?_⟩
  · rw [es]
    exact dom
  · rw [es,eq]
    exact (fixedSeedMap_spec C base f hf h).2.2.symm
end
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
