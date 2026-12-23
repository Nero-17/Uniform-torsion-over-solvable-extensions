import Mathlib

namespace Q473.GeoImage2832
open TensorProduct PrimeSpectrum
open scoped TensorProduct
noncomputable section

theorem integral_dim {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hi : Function.Injective f) (hf : f.IsIntegral) :
    ringKrullDim S = ringKrullDim R := by
  algebraize [f]
  have mono : StrictMono (comap f) := by
    intro x y h
    exact Ideal.IsIntegral.under_lt_under (R := R) (I := x.asIdeal) (J := y.asIdeal) h
  have up : ∀ x : PrimeSpectrum S, ∀ y : PrimeSpectrum R, comap f x < y →
      ∃ z, x < z ∧ comap f z = y := by
    intro x y h
    obtain ⟨q, hq, hp, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      y.asIdeal x.asIdeal h.le
    have e : comap f ⟨q, hp⟩ = y := PrimeSpectrum.ext he
    refine ⟨⟨q,hp⟩, lt_of_le_of_ne hq ?_, e⟩
    exact fun eq => h.ne ((congrArg (comap f) eq).trans e)
  change Order.krullDim (PrimeSpectrum S) = Order.krullDim (PrimeSpectrum R)
  rw [Order.krullDim_eq_iSup_coheight, Order.krullDim_eq_iSup_coheight]
  simp_rw [Order.coheight_eq_of_strictMono _ mono up]
  exact (hf.comap_surjective hi).iSup_comp (fun x : PrimeSpectrum R => (Order.coheight x : WithBot ℕ∞))

theorem affine_dim (k K A : Type*) [Field k] [Field K] [Algebra k K]
    [CommRing A] [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A] :
    ringKrullDim (K ⊗[k] A) = ringKrullDim A := by
  obtain ⟨n, g, hg, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let f := Algebra.TensorProduct.map (AlgHom.id k K) g
  have hf : Function.Injective f :=
    TensorProduct.map_injective_of_flat_flat (AlgHom.id k K).toLinearMap g.toLinearMap
      (fun _ _ h => h) hg
  have hff : f.toRingHom.Finite := RingHom.Finite.tensorProductMap
    (f := AlgHom.id k K) (RingEquiv.refl K).finite (g := g) hfin
  rw [integral_dim f.toRingHom hf hff.to_isIntegral,
    integral_dim g.toRingHom hg (show g.toRingHom.Finite from hfin).to_isIntegral,
    ringKrullDim_eq_of_ringEquiv
      (MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k K).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, ringKrullDim_eq_zero_of_field]

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
universe u

set_option backward.isDefEq.respectTransparency false in
theorem scheme_dim (X : Scheme.{u}) :
    topologicalKrullDim X = ⨆ x : X, (Order.coheight x : WithBot ℕ∞) := by
  exact (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))).trans
    Order.krullDim_eq_iSup_coheight

set_option backward.isDefEq.respectTransparency false in
theorem cover_dim {X : Scheme.{u}} (U : X.OpenCover) :
    topologicalKrullDim X = ⨆ i, topologicalKrullDim (U.X i) := by
  simp only [scheme_dim]
  apply le_antisymm
  · refine iSup_le fun x => ?_
    obtain ⟨i,y,rfl⟩ := U.exists_eq x
    exact le_iSup_of_le i (le_iSup_of_le y
      (le_of_eq (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
        (coheight_eq_of_isOpenImmersion (x := y) (U.f i)))))
  · refine iSup_le fun i => iSup_le fun y => le_iSup_of_le (U.f i y) ?_
    exact le_of_eq (congrArg (fun n : ℕ∞ => (n : WithBot ℕ∞))
      (coheight_eq_of_isOpenImmersion (x := y) (U.f i)).symm)

theorem iso_dim {X Y : Scheme.{u}} (e : X ≅ Y) :
    topologicalKrullDim X = topologicalKrullDim Y :=
  IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

abbrev extMap := Spec.map (CommRingCat.ofHom (algebraMap k K))

set_option backward.isDefEq.respectTransparency false in
theorem spec_dim {A : CommRingCat.{u}} (f : Spec A ⟶ Spec (.of k))
    [LocallyOfFiniteType f] :
    topologicalKrullDim (pullback (extMap k K) f : Scheme.{u}) = topologicalKrullDim (Spec A) := by
  obtain ⟨φ, rfl : Spec.map φ = f⟩ := Spec.homEquiv.symm.surjective f
  have h : RingHom.FiniteType φ.hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp inferInstance
  letI : Algebra k A := φ.hom.toAlgebra
  letI : Algebra.FiniteType k A := h
  refine (iso_dim (pullbackSpecIso k K A)).trans ?_
  change topologicalKrullDim (PrimeSpectrum (K ⊗[k] A)) =
    topologicalKrullDim (PrimeSpectrum A)
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  rcases subsingleton_or_nontrivial A with hA | hA
  · let f' : A →+* K ⊗[k] A := Algebra.TensorProduct.includeRight.toRingHom
    have : Subsingleton (K ⊗[k] A) := subsingleton_of_zero_eq_one
      (by simpa only [map_zero, map_one] using congrArg f' (Subsingleton.elim 0 1))
    rw [ringKrullDim_eq_bot_of_subsingleton, ringKrullDim_eq_bot_of_subsingleton]
  · exact affine_dim k K A

set_option backward.isDefEq.respectTransparency false in
theorem base_dim {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    topologicalKrullDim (pullback (extMap k K) f : Scheme.{u}) = topologicalKrullDim X := by
  rw [cover_dim (X.affineCover.pullback₁ (pullback.snd (extMap k K) f)),
    cover_dim X.affineCover]
  apply iSup_congr
  intro i
  exact (iso_dim (pullbackLeftPullbackSndIso (extMap k K) f (X.affineCover.f i))).trans
    (spec_dim k K (X.affineCover.f i ≫ f))

set_option backward.isDefEq.respectTransparency false in
theorem closure_pullback {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Z ⟶ Y)
    [UniversallyOpen g] :
    closure (Set.range (pullback.snd f g)) = g ⁻¹' closure (Set.range f) := by
  rw [Scheme.Pullback.range_snd, g.isOpenMap.preimage_closure_eq_closure_preimage g.continuous]

set_option backward.isDefEq.respectTransparency false in
theorem image_dim {X Y : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Spec (.of k))
    [QuasiCompact f] [LocallyOfFiniteType g] :
    topologicalKrullDim (closure (Set.range
      (pullback.snd f (pullback.snd (extMap k K) g)))) =
    topologicalKrullDim (closure (Set.range f)) := by
  let π := pullback.snd (extMap k K) g
  have hr : Set.range f.imageι = closure (Set.range f) :=
    (Scheme.IdealSheafData.range_subschemeι f.ker).trans f.support_ker
  have hr' : Set.range (pullback.fst π f.imageι) =
      closure (Set.range (pullback.snd f π)) := by
    rw [Scheme.Pullback.range_fst, hr, closure_pullback]
  let e := (pullback.fst π f.imageι).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hr')
  let d := f.imageι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)
  exact (IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph).symm.trans
    ((iso_dim (pullbackLeftPullbackSndIso (extMap k K) g f.imageι)).trans
    ((base_dim k K (f.imageι ≫ g)).trans
      (IsHomeomorph.topologicalKrullDim_eq _ d.isHomeomorph)))

end
end Q473.GeoImage2832
