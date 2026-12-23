import s11_2832_sys_pivotopen
import s11_2832_sys_basis
import s11_2832_proj_map
import s11_2832_proj_integral
import s11_2832_proj_germ
import Q473Plus.Effect.ProjectiveFieldEnum

namespace Q473.GeoPull2832
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
open Q473.Dominant2832
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
variable {K I : Type} [Field K] [Fintype I] {X Z : Scheme.{0}} [IsIntegral X] [IsIntegral Z]

private theorem align (π : X ⟶ Spec (CommRingCat.of K)) :
    baseField π = scalars π := by
  unfold baseField baseRing scalars
  have hid : X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ :=
    X.presheaf.map_id _
  rw [hid, Category.comp_id]
  rfl

private theorem generated (π : Z ⟶ Spec (CommRingCat.of K)) (g : Z ⟶ projective I)
    [IsClosedImmersion (prod.lift π g)] (j : live g) :
    letI := scalars π
    IntermediateField.adjoin K (Set.range (genericRatios g j)) = ⊤ := by
  let e := (Fintype.equivFin I).symm
  have hh := projective_field_generated π g e j
  have hr : (Set.range fun i => genericRatios g j (e i)) = Set.range (genericRatios g j) := by
    ext x
    exact ⟨fun ⟨i,h⟩ => ⟨e i,h⟩,fun ⟨i,h⟩ => ⟨e.symm i, by simpa using h⟩⟩
  rw [align π, hr] at hh
  exact hh

private theorem app_germ (q : X ⟶ Z) (g : Z ⟶ projective I)
    (j : live g) (h : ⊤ ≤ (q ≫ g) ⁻¹ᵁ coordOpen j.val)
    [Nonempty (q ⁻¹ᵁ projectiveOpen g j)] (i : I) :
    X.germToFunctionField (q ⁻¹ᵁ projectiveOpen g j) (q.app _ (allRatio g i j)) =
    X.germToFunctionField ⊤ ((q ≫ g).appLE (coordOpen j.val) ⊤ h (coordRatio i j.val)) := by
  rw [Scheme.Hom.comp_appLE]
  unfold Scheme.Hom.appLE Scheme.germToFunctionField
  simp only [CommRingCat.hom_comp,RingHom.comp_apply]
  exact (X.presheaf.germ_res_apply (homOfLE h) (genericPoint X) trivial
    (q.app _ (allRatio g i j))).symm

theorem geometric_pull (π : X ⟶ Spec (CommRingCat.of K)) (M : X.Modules)
    (line : isLineModule M) :
    letI := globalScalars π M
    letI := scalars π
    ∀ (b : Module.Basis I K Γ(M,⊤)) (j : I),
    ∃ (U : X.Opens) (_ : Nonempty U) (hU : IsAffineOpen U)
      (r : I → Γ(X,U)) (Y : Scheme.{0}) (_ : IsIntegral Y)
      (p : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ projective I)
      (q : Spec Γ(X,U) ⟶ Y) (l : live g),
      letI := scalars p
      IsClosedImmersion (prod.lift p g) ∧ IsDominant q ∧ q ≫ p = hU.fromSpec ≫ π ∧
      l.val = j ∧ r j = 1 ∧
      (∀ i, M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (b i) =
        r i • M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (b j)) ∧
      ∃ E : Y.functionField →ₐ[K] X.functionField, Function.Injective E ∧
        (∀ i, E (genericRatios g l i) = X.germToFunctionField U (r i)) ∧
        (∀ i, genericValue M (b i) = E (genericRatios g l i) • genericValue M (b j)) ∧
        E.fieldRange = IntermediateField.adjoin K
          (Set.range fun i => (X.germToFunctionField U (r i) : X.functionField)) := by
  classical
  letI := globalScalars π M
  letI := scalars π
  intro b j
  obtain ⟨U,h,hU,_,r,rj,hr,hgen⟩ := PivotOpen2832.pivot M line b j (b.ne_zero j)
  letI : Nonempty U := ⟨⟨_,h⟩⟩
  obtain ⟨u,hu,huv⟩ := projective_map2832 r j rj
  let F := prod.lift (hU.fromSpec ≫ π) u
  letI : QuasiSeparatedSpace (projective I) := by
    unfold projective
    infer_instance
  letI : QuasiSeparated (prod.snd : Spec (CommRingCat.of K) ⨯ projective I ⟶ projective I) :=
    MorphismProperty.of_isPullback (P := @QuasiSeparated)
      (IsPullback.of_hasBinaryProduct' (Spec (CommRingCat.of K)) (projective I))
      (inferInstance : QuasiSeparated (terminal.from (Spec (CommRingCat.of K))))
  letI : QuasiCompact F := QuasiCompact.of_comp F prod.snd
  letI : IsIntegral F.image := Q473Proj2832.image_integral F
  let p := F.imageι ≫ prod.fst
  let g := F.imageι ≫ prod.snd
  let q := F.toImage
  letI : IsDominant q := by unfold q; infer_instance
  have hp : q ≫ p = hU.fromSpec ≫ π := by
    unfold p q
    rw [← Category.assoc, F.toImage_imageι]
    exact prod.lift_fst _ _
  have hg : q ≫ g = u := by
    unfold g q
    rw [← Category.assoc, F.toImage_imageι]
    exact prod.lift_snd _ _
  have hc : prod.lift p g = F.imageι := by
    apply prod.hom_ext <;> simp [p,g]
  letI : IsClosedImmersion (prod.lift p g) := by rw [hc]; infer_instance
  have ht : ⊤ ≤ (q ≫ g) ⁻¹ᵁ coordOpen j := by rw [hg]; exact hu
  let l : live g := ⟨j, ⟨⟨q (genericPoint (Spec Γ(X,U))),
    ht (show genericPoint (Spec Γ(X,U)) ∈ (⊤ : (Spec Γ(X,U)).Opens) from trivial)⟩⟩⟩
  letI := scalars p
  letI := scalars (hU.fromSpec ≫ π)
  letI := affine_dominant hU
  obtain ⟨e,_,he⟩ := affine_pull_equiv hU π
  obtain ⟨d,_,hd⟩ := dominant_embedding q (hU.fromSpec ≫ π) p hp
  let E := e.symm.toAlgHom.comp d
  have eval (i : I) : E (genericRatios g l i) = X.germToFunctionField U (r i) := by
    letI : Nonempty (projectiveOpen g l) := l.property
    letI := preimage_nonempty q (projectiveOpen g l)
    have hv : (q ≫ g).appLE (coordOpen j) ⊤ ht (coordRatio i j) =
        (Scheme.ΓSpecIso Γ(X,U)).inv (r i) := by
      apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(X,U)).hom).injective
      rw [show (Scheme.ΓSpecIso Γ(X,U)).hom ((Scheme.ΓSpecIso Γ(X,U)).inv (r i)) = r i from
        ConcreteCategory.congr_hom (Scheme.ΓSpecIso Γ(X,U)).inv_hom_id _]
      have aux (v : Spec Γ(X,U) ⟶ projective I) (eq : v = u)
          (h : ⊤ ≤ v ⁻¹ᵁ coordOpen j) :
          (Scheme.ΓSpecIso Γ(X,U)).hom (v.appLE (coordOpen j) ⊤ h (coordRatio i j)) = r i := by
        subst v
        exact huv i
      exact aux _ hg ht
    change e.symm (d (F.image.germToFunctionField (projectiveOpen g l) (allRatio g i l))) = _
    apply e.symm_apply_eq.mpr
    rw [hd, he, app_germ q g l ht i]
    exact congrArg (fun a => (Spec Γ(X,U)).germToFunctionField ⊤ a) hv
  refine ⟨U, inferInstance, hU, r, F.image, inferInstance, p, g, q, l,
    inferInstance, inferInstance, hp, rfl, rj, hr, E, E.injective, eval, ?_, ?_⟩
  · intro i
    rw [eval]
    exact hgen i
  · rw [AlgHom.fieldRange_eq_map, ← generated p g l, IntermediateField.adjoin_map,
      ← Set.range_comp]
    exact congrArg (fun t : I → X.functionField => IntermediateField.adjoin K (Set.range t))
      (funext eval)

#print axioms geometric_pull
end
end Q473.GeoPull2832
