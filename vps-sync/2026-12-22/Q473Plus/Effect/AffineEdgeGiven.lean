import Q473Plus.Effect.AffineEdge
import Q473Plus.Effect.HeightRecipe
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas MvPolynomial
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
variable {K R Ω : Type} [Field K] [CommRing R] [Algebra K R] [Field Ω] [Algebra K Ω]
  {a : Ranked K} {n m : ℕ} (C : SeedAtlas a n)


def affineEdgeData [DecidableEq R] [Encodable K] (φ : C.R →ₐ[K] R) (r : Fin m → R)
    (full : Algebra.adjoin K (Set.range r) = ⊤) (E : List (Formula K (Fin m))) :
    List (Formula K (Fin m)) × (Fin C.m → Formula K (Fin m)) :=
  (E,fun i => (localFormula r full (φ (C.x i))).val)

theorem affineEdgeData_spec [DecidableEq R] [Encodable K] (φ : C.R →ₐ[K] R) (r : Fin m → R)
    (full : Algebra.adjoin K (Set.range r) = ⊤) (E : List (Formula K (Fin m))) (hE : relations r E) :
    relations r (affineEdgeData C φ r full E).1 ∧
      ∀ i, chartExpression r ((affineEdgeData C φ r full E).2 i) = φ (C.x i) :=
  ⟨hE,fun i => (localFormula r full (φ (C.x i))).property⟩

set_option maxHeartbeats 900000 in
theorem affine_edge_given (φ : C.R →ₐ[K] R) (r : Fin m → R) (full : Algebra.adjoin K (Set.range r) = ⊤)
    (E : List (Formula K (Fin m))) (g : Fin C.m → Formula K (Fin m))
    (hE : relations r E) (hg : ∀ i, chartExpression r (g i) = φ (C.x i)) :
      let q := Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ C.chart
      let edge := edgeList C g (List.finRange C.m)
      (∀ (x : Fin C.m → Ω) z, chartPoint C x z → ∀ y, Atlas.Query.holds id edge (Sum.elim y x) →
        Atlas.Query.holds id (patchBase E) y → ∃ w, affineRef (K := K) r y w ∧ q w = z) ∧
      (∀ (v : C.R →ₐ[K] Ω) (u : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of R)),
        u ≫ q = Spec.map (CommRingCat.ofHom v.toRingHom) ≫ C.chart →
        ∃ y, Atlas.Query.holds id edge (Sum.elim y (fun i => v (C.x i))) ∧
          Atlas.Query.holds id (patchBase E) y ∧ affineRef (K := K) r y (u (IsLocalRing.closedPoint Ω))) := by
  constructor
  · rintro x z ⟨v,hv,rfl⟩ y edge src
    obtain ⟨w,hw⟩ := (patch_points r full E hE y).mp ((patchBase_spec E y).mp src)
    have eq : w.comp φ = v := by
      have agree (i : Fin C.m) : (w.comp φ) (C.x i) = v (C.x i) := by
        rw [AlgHom.comp_apply,← hg,expression_map,show (fun k => w (r k)) = y from funext hw,hv]
        exact (edgeList_spec C g y x _).mp edge i (by simp)
      have same : (w.comp φ).comp (aeval C.x) = v.comp (aeval C.x) := by
        ext i
        simp only [AlgHom.comp_apply,aeval_X]
        exact agree i
      have onto : Function.Surjective (aeval (R := K) C.x) := by
        rw [← AlgHom.range_eq_top,← Algebra.adjoin_range_eq_range_aeval,C.full]
      apply AlgHom.ext
      intro t
      obtain ⟨p,rfl⟩ := onto t
      exact DFunLike.congr_fun same p
    refine ⟨_,⟨w,hw,rfl⟩,?_⟩
    subst v
    rfl
  · intro v u h
    have e : CommRingCat.ofHom φ.toRingHom ≫ Spec.preimage u = CommRingCat.ofHom v.toRingHom := by
      apply Spec.map_injective
      rw [Spec.map_comp,Spec.map_preimage]
      apply (cancel_mono C.chart).mp
      rw [Category.assoc]
      exact h
    have evalφ (t : C.R) : (Spec.preimage u).hom (φ t) = v t :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) t
    let w : R →ₐ[K] Ω := ⟨(Spec.preimage u).hom,fun k => by
      change (Spec.preimage u).hom (algebraMap K R k) = _
      rw [← φ.commutes k,evalφ,v.commutes]⟩
    refine ⟨fun i => w (r i),(edgeList_spec C g _ _ _).mpr ?_,
      (patchBase_spec _ _).mpr ((patch_points r full E hE _).mpr ⟨w,fun _ => rfl⟩),
      w,fun _ => rfl,?_⟩
    · intro i _
      rw [← expression_map w r,hg]
      exact evalφ _
    · change Spec.map (Spec.preimage u) _ = _
      rw [Spec.map_preimage]
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
