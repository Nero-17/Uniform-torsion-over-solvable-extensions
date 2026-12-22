import Q473Plus.Effect.ChartPoint
import Q473Plus.Effect.FiniteRelations
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry Atlas MvPolynomial
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg SeedAtlas.openChart
variable {K R Ω : Type} [Field K] [CommRing R] [Algebra K R] [Field Ω] [Algebra K Ω]
  {a : Ranked K} {n m : ℕ} (C : SeedAtlas a n)

def edgeList (g : Fin C.m → Formula K (Fin m)) :
    List (Fin C.m) → Query K (Fin m ⊕ Fin C.m)
  | [] => .atom (.zero (.coeff 0))
  | i :: rest => .both (.atom (.zero (.sub ((g i).relabel Sum.inl) (.var (.inr i)))))
      (edgeList g rest)

theorem edgeList_spec (g : Fin C.m → Formula K (Fin m)) (y : Fin m → Ω) (x : Fin C.m → Ω)
    (s : List (Fin C.m)) :
    Atlas.Query.holds id (edgeList C g s) (Sum.elim y x) ↔
      ∀ i ∈ s, chartExpression y (g i) = x i := by
  induction s with
  | nil => simp [edgeList,Atlas.Query.holds,Test.holds,Formula.poly]
  | cons i s ih =>
    rw [edgeList,Atlas.Query.holds,ih,Atlas.Query.holds,Test.holds]
    simp only [Formula.poly,map_sub,Formula.eval_relabel,aeval_X,Sum.elim_inr,sub_eq_zero]
    change (aeval y ((g i).poly id) = x i ∧ _) ↔ _
    rw [expression_aeval]
    simp

def affineRef (r : Fin m → R) (y : Fin m → Ω) (w : ↥(Spec (CommRingCat.of R))) : Prop :=
  ∃ u : R →ₐ[K] Ω, (∀ i, u (r i) = y i) ∧
    Spec.map (CommRingCat.ofHom u.toRingHom) (IsLocalRing.closedPoint Ω) = w

set_option maxHeartbeats 900000 in
theorem affine_edge (φ : C.R →ₐ[K] R) (r : Fin m → R) (full : Algebra.adjoin K (Set.range r) = ⊤) :
    ∃ (E : List (Formula K (Fin m))) (g : Fin C.m → Formula K (Fin m)),
      relations r E ∧ (∀ i, chartExpression r (g i) = φ (C.x i)) ∧
      let q := Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ C.chart
      let edge := edgeList C g (List.finRange C.m)
      (∀ (x : Fin C.m → Ω) z, chartPoint C x z → ∀ y, Atlas.Query.holds id edge (Sum.elim y x) →
        Atlas.Query.holds id (patchBase E) y → ∃ w, affineRef (K := K) r y w ∧ q w = z) ∧
      (∀ (v : C.R →ₐ[K] Ω) (u : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of R)),
        u ≫ q = Spec.map (CommRingCat.ofHom v.toRingHom) ≫ C.chart →
        ∃ y, Atlas.Query.holds id edge (Sum.elim y (fun i => v (C.x i))) ∧
          Atlas.Query.holds id (patchBase E) y ∧ affineRef (K := K) r y (u (IsLocalRing.closedPoint Ω))) := by
  obtain ⟨E,hE⟩ := finite_relations (K := K) r
  have rep (i : Fin C.m) : ∃ g : Formula K (Fin m), chartExpression r g = φ (C.x i) := by
    have onto : Function.Surjective (aeval (R := K) r) := by
      rwa [← AlgHom.range_eq_top,← Algebra.adjoin_range_eq_range_aeval]
    obtain ⟨p,hp⟩ := onto (φ (C.x i))
    obtain ⟨g,rfl⟩ := formula_surj p
    exact ⟨g,(expression_aeval r g).symm.trans hp⟩
  choose g hg using rep
  refine ⟨E,g,hE,hg,?_,?_⟩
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
