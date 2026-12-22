import Mathlib
import Q473Plus.Effect.ImageRing
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Order
noncomputable section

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
end Q473Plus.Effect.Payload
