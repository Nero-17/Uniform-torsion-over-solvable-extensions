import Mathlib

namespace Q473.Geo2832
open AlgebraicGeometry CategoryTheory TopologicalSpace Topology
open scoped AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem integral_dim (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S] :
    ringKrullDim S = ringKrullDim R := by
  let f := PrimeSpectrum.comap (algebraMap R S)
  have mono : StrictMono f := by
    intro p q hp
    exact Ideal.IsIntegral.under_lt_under (R := R) (show p.asIdeal < q.asIdeal from hp)
  have up : ∀ p q, f p < q → ∃ p', p < p' ∧ f p' = q := by
    intro p q hp
    obtain ⟨I, hI, hi, he⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime q.asIdeal p.asIdeal hp.le
    have eq : f ⟨I, hi⟩ = q := PrimeSpectrum.ext he
    refine ⟨⟨I, hi⟩, lt_of_le_of_ne (show p ≤ (⟨I, hi⟩ : PrimeSpectrum S) from hI) ?_, eq⟩
    intro e
    exact hp.ne ((congrArg f e).trans eq)
  refine le_antisymm (Order.krullDim_le_of_strictMono f mono) ?_
  change Order.krullDim (PrimeSpectrum R) ≤ Order.krullDim (PrimeSpectrum S)
  rw [Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun q => ?_
  obtain ⟨p, rfl⟩ := Algebra.IsIntegral.comap_surjective R S q
  change (Order.coheight (f p) : WithBot ℕ∞) ≤ _
  rw [← Order.coheight_eq_of_strictMono f mono up]
  exact Order.coheight_le_krullDim p

private theorem integral_trdeg_zero (R S : Type u) [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S]
    [FaithfulSMul R S] : Algebra.trdeg R S = 0 := by
  have h : Algebra.IsAlgebraic R S :=
    ⟨fun x => (Algebra.IsIntegral.isIntegral (R := R) x).isAlgebraic⟩
  exact trdeg_eq_zero_iff.2 h

private theorem affine_dim (k A K : Type u) [Field k] [CommRing A] [IsDomain A]
    [Field K] [Algebra k A] [Algebra.FiniteType k A] [Algebra A K]
    [IsFractionRing A K] [Algebra k K] [IsScalarTower k A K] :
    ∃ n : ℕ, ringKrullDim A = n ∧ Algebra.trdeg k K = n := by
  obtain ⟨n, g, inj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  letI := g.toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial (Fin n) k) A :=
    IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
  letI : FaithfulSMul (MvPolynomial (Fin n) k) A :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  letI : Algebra.IsIntegral (MvPolynomial (Fin n) k) A := ⟨fun a => hint a⟩
  letI : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (IsFractionRing.injective A K)
  letI : Module.IsTorsionFree A K :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (IsFractionRing.injective A K)
  haveI : Algebra.IsAlgebraic A K :=
    (IsFractionRing.isAlgebraic_iff' A A K).mp inferInstance
  refine ⟨n, ?_, ?_⟩
  · rw [integral_dim (MvPolynomial (Fin n) k) A,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add]
    simp
  · rw [← trdeg_add_eq k A (A := K), trdeg_eq_zero (R := A) (A := K), add_zero,
      ← trdeg_add_eq k (MvPolynomial (Fin n) k) (A := A),
      integral_trdeg_zero (MvPolynomial (Fin n) k) A, add_zero]
    simp

private theorem point_dim (X : Scheme.{u}) :
    topologicalKrullDim X = Order.krullDim X := by
  exact Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))

private theorem spec_dim {X : Scheme.{u}} {U : X.Opens} (h : IsAffineOpen U) :
    topologicalKrullDim U.toScheme = ringKrullDim Γ(X, U) := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, U)]
  change topologicalKrullDim U.toScheme = topologicalKrullDim (Spec Γ(X, U))
  exact IsHomeomorph.topologicalKrullDim_eq _ h.isoSpec.hom.homeomorph.isHomeomorph

/-- The k-structure is a map to global sections. Finite type is used
in its affine-local form. The common field is the generic stalk. -/
theorem geo_dim (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
    (base : k →+* Γ(X, ⊤))
    (finite : ∀ V : X.Opens, IsAffineOpen V →
      ((X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom.comp base).FiniteType)
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI := ((X.germToFunctionField ⊤).hom.comp base).toAlgebra
    IsFractionRing Γ(X, U) X.functionField ∧
    topologicalKrullDim X = ringKrullDim Γ(X, U) ∧
    ∃ n : ℕ, ringKrullDim Γ(X, U) = n ∧ Algebra.trdeg k X.functionField = n := by
  letI := ((X.germToFunctionField ⊤).hom.comp base).toAlgebra
  have chart (V : X.Opens) (hv : IsAffineOpen V) [Nonempty V] :
      ∃ n : ℕ, ringKrullDim Γ(X, V) = n ∧ Algebra.trdeg k X.functionField = n := by
    letI := ((X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom.comp base).toAlgebra
    haveI : Algebra.FiniteType k Γ(X, V) := RingHom.finiteType_algebraMap.mp (finite V hv)
    haveI := functionField_isFractionRing_of_isAffineOpen X V hv
    haveI : IsScalarTower k Γ(X, V) X.functionField := by
      apply IsScalarTower.of_algebraMap_eq
      intro a
      exact (X.presheaf.germ_res_apply (homOfLE (le_top : V ≤ ⊤)) (genericPoint X)
        (((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr (by simpa using ‹Nonempty V›))
        (base a)).symm
    exact affine_dim k Γ(X, V) X.functionField
  refine ⟨functionField_isFractionRing_of_isAffineOpen X U hU, ?_, chart U hU⟩
  obtain ⟨n, hn, tn⟩ := chart U hU
  apply le_antisymm
  · rw [point_dim, Order.krullDim_eq_iSup_coheight]
    refine iSup_le fun x => ?_
    obtain ⟨V, hv, hx, _⟩ := exists_isAffineOpen_mem_and_subset
      (U := ⊤) (x := x) (by simp)
    letI : Nonempty V := ⟨⟨x, hx⟩⟩
    obtain ⟨m, hm, tm⟩ := chart V hv
    have e : m = n := by exact_mod_cast tm.symm.trans tn
    let y : V.toScheme := ⟨x, hx⟩
    change (Order.coheight (V.ι y) : WithBot ℕ∞) ≤ _
    rw [V.ι.isOpenEmbedding.coheight_eq, hn, ← e, ← hm, ← spec_dim hv, point_dim]
    exact Order.coheight_le_krullDim y
  · rw [← spec_dim hU]
    exact U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le

end Q473.Geo2832
