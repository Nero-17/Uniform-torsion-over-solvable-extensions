import Mathlib

namespace Q473.ComponentDimension1240
open CategoryTheory AlgebraicGeometry Order Opposite
noncomputable section

-- Local copies of the original Q473Plus.Effect.ImageRing and AffineDimension
-- arguments, checked against the project's portable.tsv digests.
section
variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K))

def baseRing (V : X.Opens) : K →+* Γ(X,V) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ π.appTop ≫ X.presheaf.map (homOfLE le_top).op).hom

@[instance_reducible] def baseField : Algebra K X.functionField :=
  ((X.germToFunctionField ⊤).hom.comp (baseRing π ⊤)).toAlgebra

variable (V : X.Opens) [Nonempty V]

theorem base_germ (a : K) :
    X.germToFunctionField V (baseRing π V a) =
      X.germToFunctionField ⊤ (baseRing π ⊤ a) := by
  unfold baseRing Scheme.germToFunctionField
  simp only [CommRingCat.hom_comp,RingHom.comp_apply]
  conv_lhs => rw [← ConcreteCategory.comp_apply]; erw [X.presheaf.germ_res]
  conv_rhs => rw [← ConcreteCategory.comp_apply]; erw [X.presheaf.germ_res]

end

section
private theorem integral_dim (R S : Type) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra R S] [Algebra.IsIntegral R S] (inj : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  let f := PrimeSpectrum.comap (algebraMap R S)
  have mono : StrictMono f := fun _ _ h => Ideal.IsIntegral.under_lt_under h
  have up : ∀ a b, f a < b → ∃ c, a < c ∧ f c = b := by
    intro a b h
    obtain ⟨q, hq, hprime, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
      b.asIdeal a.asIdeal h.le
    let c : PrimeSpectrum S := ⟨q, hprime⟩
    have e : f c = b := PrimeSpectrum.ext he
    exact ⟨c, lt_of_le_of_ne hq (fun eq => h.ne (congrArg f eq |>.trans e)), e⟩
  have bot : f ⊥ = ⊥ := by
    apply PrimeSpectrum.ext
    exact Ideal.comap_bot_of_injective _ inj
  unfold ringKrullDim
  rw [← coheight_bot_eq_krullDim, ← coheight_bot_eq_krullDim, coheight_eq_of_strictMono f mono up, bot]

theorem affine_dimension (K R : Type) [Field K] [CommRing R] [IsDomain R]
    [Algebra K R] [Algebra.FiniteType K R] :
    ∃ n : ℕ, ringKrullDim R = n ∧ Algebra.trdeg K R = n := by
  obtain ⟨n, f, inj, int⟩ := exists_integral_inj_algHom_of_fg K R
  let P := MvPolynomial (Fin n) K
  let : Algebra P R := f.toRingHom.toAlgebra
  have : IsScalarTower K P R := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  have : FaithfulSMul P R := (faithfulSMul_iff_algebraMap_injective P R).mpr inj
  have : Algebra.IsIntegral P R := ⟨int⟩
  refine ⟨n, ?_, ?_⟩
  · rw [integral_dim P R inj]
    unfold P
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_isField (Field.toIsField K)]
    simp
  · rw [← trdeg_add_eq K P, show Algebra.trdeg P R = 0 from trdeg_eq_zero, add_zero]
    unfold P
    rw [MvPolynomial.trdeg_of_isDomain]
    simp

variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]
  (π : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType π]

theorem affine_open_dimension (U : X.Opens) [Nonempty U] (h : IsAffineOpen U) :
    letI := baseField π
    ∃ n : ℕ, topologicalKrullDim U = n ∧ Algebra.trdeg K X.functionField = n := by
  let _ := baseField π
  let _ := (baseRing π U).toAlgebra
  have : Algebra.FiniteType K Γ(X,U) := by
    apply RingHom.finiteType_algebraMap.mp
    exact (π.finiteType_appLE (isAffineOpen_top _) h le_top).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of K)).inv.hom
        (ConcreteCategory.bijective_of_isIso _).2)
  have : IsFractionRing Γ(X,U) X.functionField := functionField_isFractionRing_of_isAffineOpen X U h
  have : IsScalarTower K Γ(X,U) X.functionField :=
    IsScalarTower.of_algebraMap_eq (fun r => (base_germ π U r).symm)
  obtain ⟨n,dim,td⟩ := affine_dimension K Γ(X,U)
  refine ⟨n, ?_, ?_⟩
  · exact (IsHomeomorph.topologicalKrullDim_eq _ h.isoSpec.hom.homeomorph.isHomeomorph).trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X,U)).trans dim)
  · rw [← trdeg_add_eq K Γ(X,U), td,
      trdeg_eq_zero_iff.mpr (IsLocalization.isAlgebraic X.functionField (nonZeroDivisors Γ(X,U))), add_zero]

attribute [local instance] specializationOrder in
private theorem local_dim_le (Y : Scheme.{0}) (V : Y.Opens) (x : Y) (hx : x ∈ V) :
    (↑(coheight x) : WithBot ℕ∞) ≤ topologicalKrullDim V := by
  have e := Topology.IsOpenEmbedding.coheight_eq (X := (V : Scheme)) (Y := Y) (x := ⟨x,hx⟩) _ V.ι.isOpenEmbedding
  change coheight x = _ at e
  rw [e]
  change _ ≤ topologicalKrullDim (V : Scheme)
  unfold topologicalKrullDim
  rw [krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := (V : Scheme)))]
  exact coheight_le_krullDim (α := (V : Scheme)) ⟨x,hx⟩

theorem function_field_dimension :
    letI := baseField π
    ∃ n : ℕ, topologicalKrullDim X = n ∧ Algebra.trdeg K X.functionField = n := by
  let _ := baseField π
  obtain ⟨_,⟨U,hU,rfl⟩,hx,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial) (⊤ : X.Opens).isOpen
  have : Nonempty U := ⟨⟨_,hx⟩⟩
  obtain ⟨n, dim, td⟩ := affine_open_dimension π U hU
  refine ⟨n, le_antisymm ?_ (dim.ge.trans ((show X.Opens from U).ι.isOpenEmbedding.isInducing.topologicalKrullDim_le)), td⟩
  unfold topologicalKrullDim
  rw [krullDim_eq_iSup_coheight]
  apply iSup_le
  intro Z
  let x := irreducibleSetEquivPoints Z
  rw [← coheight_orderIso irreducibleSetEquivPoints Z]
  obtain ⟨_,⟨V,hV,rfl⟩,hx,-⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ (⊤ : X.Opens) from trivial) (⊤ : X.Opens).isOpen
  have : Nonempty V := ⟨⟨_,hx⟩⟩
  obtain ⟨m, dm, tm⟩ := affine_open_dimension π V hV
  have eq : m = n := Nat.cast_injective (tm.symm.trans td)
  exact (local_dim_le X V x hx).trans (dm.trans (congrArg _ eq)).le
end

variable {X Y : Scheme.{0}} {K : Type} [Field K]

private theorem image_integral (u : X ⟶ Y) [QuasiCompact u] [IsIntegral X] :
    IsIntegral u.image := by
  have hir := ((IrreducibleSpace.isIrreducible_univ X).image u.toImage
    u.toImage.continuous.continuousOn).closure
  rw [Set.image_univ, u.toImage.denseRange.closure_eq] at hir
  haveI : IrreducibleSpace u.image := (irreducibleSpace_def _).mpr hir
  haveI : IsReduced u.image := by
    constructor
    intro U
    have inj : Function.Injective (u.toImage.app U) :=
      TopCat.Presheaf.app_injective_of_stalkFunctor_map_injective
        (F := u.image.sheaf) u.toImage.c U (fun x _ => u.stalkFunctor_toImage_injective x)
    exact isReduced_of_injective (u.toImage.app U).hom inj
  exact isIntegral_of_irreducibleSpace_of_isReduced _

section
variable [IsIntegral X] [IsIntegral Y] (g : X ⟶ Y) [IsDominant g]

private theorem generic_eq : g (genericPoint X) = genericPoint Y := by
  have h := (genericPoint_spec X).image g.continuous
  rw [Set.image_univ, g.denseRange.closure_eq] at h
  exact h.eq (genericPoint_spec Y)

private def pullField : Y.functionField →+* X.functionField :=
  (Y.presheaf.stalkSpecializes (specializes_of_eq (generic_eq g)) ≫
    g.stalkMap (genericPoint X)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem pullField_top (a : Γ(Y, ⊤)) :
    pullField g (Y.germToFunctionField ⊤ a) =
      X.germToFunctionField ⊤ (g.appTop a) := by
  unfold pullField Scheme.germToFunctionField
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
  erw [← Category.assoc, TopCat.Presheaf.germ_stalkSpecializes, Scheme.Hom.germ_stalkMap]
  rfl

private theorem pullField_qf [LocallyQuasiFinite g] : (pullField g).QuasiFinite := by
  have h : (g.stalkMap (genericPoint X)).hom.QuasiFinite := g.quasiFiniteAt _
  apply RingHom.QuasiFinite.comp h
  apply RingHom.QuasiFinite.of_finite
  let e := Y.presheaf.stalkCongr (Inseparable.of_eq (generic_eq g).symm)
  exact e.commRingCatIsoToRingEquiv.finite

set_option backward.isDefEq.respectTransparency false in
private theorem dominant_dimension [LocallyQuasiFinite g]
    (π : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType π]
    [LocallyOfFiniteType (g ≫ π)] :
    topologicalKrullDim X = topologicalKrullDim Y := by
  letI := baseField π
  letI := baseField (g ≫ π)
  letI := (pullField g).toAlgebra
  haveI : Algebra.QuasiFinite Y.functionField X.functionField := (pullField_qf g).toAlgebra
  haveI : Module.Finite Y.functionField X.functionField := Module.Finite.of_quasiFinite
  haveI : IsScalarTower K Y.functionField X.functionField := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    change X.germToFunctionField ⊤ (baseRing (g ≫ π) ⊤ a) =
      pullField g (Y.germToFunctionField ⊤ (baseRing π ⊤ a))
    rw [pullField_top]
    simp [baseRing, Scheme.Hom.comp_appTop]
  obtain ⟨n, hn, tn⟩ := function_field_dimension (g ≫ π)
  obtain ⟨m, hm, tm⟩ := function_field_dimension π
  have ht : Algebra.trdeg K X.functionField = Algebra.trdeg K Y.functionField := by
    rw [← trdeg_add_eq K Y.functionField, show Algebra.trdeg Y.functionField X.functionField = 0
      from trdeg_eq_zero, add_zero]
  have eq : n = m := Nat.cast_injective (tn.symm.trans (ht.trans tm))
  subst m
  exact hn.trans hm.symm
end

private theorem image_dim (u : X ⟶ Y) [QuasiCompact u] :
    topologicalKrullDim u.image = topologicalKrullDim (closure (Set.range u)) := by
  change topologicalKrullDim ↥(u.ker.support : Set Y) = _
  rw [u.support_ker]

theorem component_dimension (π : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType π]
    (f : X ⟶ Y) [QuasiCompact f] [LocallyQuasiFinite f] [LocallyOfFiniteType (f ≫ π)]
    (C : Set X) (hC : C ∈ irreducibleComponents X) :
    topologicalKrullDim C = topologicalKrullDim (closure (f '' C)) := by
  have hir : IsIrreducible C := hC.1
  let z := hir.genericPoint
  let u := X.fromSpecResidueField z
  have hu : Set.range u.imageι = C := by
    change Set.range u.ker.subschemeι = C
    rw [Scheme.IdealSheafData.range_subschemeι, u.support_ker]
    unfold u
    rw [Scheme.range_fromSpecResidueField]
    exact hir.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ hC)
  haveI : IsIntegral u.image := image_integral u
  let v := u.imageι ≫ f
  haveI : IsIntegral v.image := image_integral v
  haveI : LocallyQuasiFinite (v.toImage ≫ v.imageι) := by
    rw [v.toImage_imageι]
    unfold v
    infer_instance
  haveI : LocallyQuasiFinite v.toImage := LocallyQuasiFinite.of_comp _ v.imageι
  haveI : LocallyOfFiniteType (v.toImage ≫ v.imageι ≫ π) := by
    rw [← Category.assoc, v.toImage_imageι]
    unfold v
    rw [Category.assoc]
    infer_instance
  have hr : Set.range v = f '' C := by
    change Set.range (f ∘ u.imageι) = _
    rw [Set.range_comp, hu]
  have hc : topologicalKrullDim u.image = topologicalKrullDim C := by
    change topologicalKrullDim ↥(u.ker.support : Set X) = _
    rw [← Scheme.IdealSheafData.range_subschemeι, hu]
  rw [← hc, ← hr, ← image_dim v]
  exact dominant_dimension v.toImage (v.imageι ≫ π)

end
end Q473.ComponentDimension1240
