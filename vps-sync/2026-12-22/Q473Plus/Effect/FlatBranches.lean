import Q473Plus.Effect.BranchLabels
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
variable {K : Type} [Field K] {T B : Scheme.{0}}

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 3000

private theorem branch_embedding {R : Type} [CommRing R] [Algebra K R]
    (r : T ⟶ B) (b : Spec (CommRingCat.of K) ⟶ B)
    (j : Spec (CommRingCat.of R) ≅ pullback r b)
    (eq : j.hom ≫ pullback.snd r b = Spec.map (CommRingCat.ofHom (algebraMap K R))) :
    Nonempty ({t : Spec (CommRingCat.of K) ⟶ T // t ≫ r = b} ↪ (R →ₐ[K] K)) := by
  let ι := {t : Spec (CommRingCat.of K) ⟶ T // t ≫ r = b}
  let x (t : ι) := pullback.lift t.val (𝟙 _) (show t.val ≫ r = 𝟙 _ ≫ b by rw [t.property,Category.id_comp])
  have lift (t : ι) : ∃ v : R →ₐ[K] K, Spec.map (CommRingCat.ofHom v.toRingHom) ≫ j.hom = x t := by
    let f := Spec.preimage (x t ≫ j.inv)
    have base : CommRingCat.ofHom (algebraMap K R) ≫ f = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp,show Spec.map f = _ from Spec.map_preimage _,← eq,Spec.map_id]
      simp [x]
    let v : R →ₐ[K] K := ⟨f.hom,fun a => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom base) a⟩
    refine ⟨v,?_⟩
    change Spec.map f ≫ j.hom = _
    rw [show Spec.map f = _ from Spec.map_preimage _,Category.assoc,j.inv_hom_id,Category.comp_id]
  choose v hv using lift
  refine ⟨⟨v,?_⟩⟩
  intro t u h
  have he : x t = x u := by rw [← hv,← hv u,h]
  apply Subtype.ext
  simpa [x] using congrArg (fun y => y ≫ pullback.fst r b) he

theorem finiteFlat_charts (r : T ⟶ B) [IsFinite r] [AlgebraicGeometry.Flat r]
    (d : ℕ) (b : Spec (CommRingCat.of K) ⟶ B)
    (bd : r.finrank (b (IsLocalRing.closedPoint K)) ≤ d) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (_ : Module.Finite K R),
      Module.finrank K R ≤ d ∧
      Nonempty ({t : Spec (CommRingCat.of K) ⟶ T // t ≫ r = b} ↪ (R →ₐ[K] K)) := by
  let : IsAffine (pullback r b) := isAffine_of_isAffineHom (pullback.snd r b)
  let j := (pullback r b).isoSpec.symm
  let R := Γ(pullback r b, ⊤)
  let f := Spec.preimage (j.hom ≫ pullback.snd r b)
  let : Algebra K R := f.hom.toAlgebra
  have eq : j.hom ≫ pullback.snd r b = Spec.map (CommRingCat.ofHom (algebraMap K R)) :=
    (Spec.map_preimage _).symm
  have : Module.Finite K R := by
    apply RingHom.finite_algebraMap.mp
    apply (IsFinite.SpecMap_iff (CommRingCat.ofHom (algebraMap K R))).mp
    rw [← eq]
    infer_instance
  refine ⟨R,inferInstance,inferInstance,inferInstance,?_,branch_embedding r b j eq⟩
  calc
    Module.finrank K R = Module.rankAtStalk R (IsLocalRing.closedPoint K) := by
      rw [Module.rankAtStalk_eq_finrank_of_free]
      rfl
    _ = (Spec.map (CommRingCat.ofHom (algebraMap K R))).finrank (IsLocalRing.closedPoint K) :=
      (Scheme.Hom.finrank_SpecMap_algebraMap K R _).symm
    _ = (j.hom ≫ pullback.snd r b).finrank (IsLocalRing.closedPoint K) := by rw [eq]
    _ = (pullback.snd r b).finrank (IsLocalRing.closedPoint K) :=
      congrFun (Scheme.Hom.finrank_comp_left_of_isIso j.hom (pullback.snd r b)) _
    _ = r.finrank (b (IsLocalRing.closedPoint K)) :=
      Scheme.Hom.finrank_pullback_snd r b (IsLocalRing.closedPoint K)
    _ ≤ d := bd
#print axioms finiteFlat_charts
end Q473Plus.Effect.Payload.GeometricFamily
