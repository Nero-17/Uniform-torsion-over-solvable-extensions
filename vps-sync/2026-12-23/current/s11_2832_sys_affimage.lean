import Mathlib

open AlgebraicGeometry MvPolynomial
noncomputable section
namespace Q473.AffImage2832

variable (k : Type) [Field k] {A I : Type} [CommRing A] [IsDomain A] [Algebra k A]
    (r : I → A)

abbrev ev := aeval (R := k) r
abbrev relations := RingHom.ker (ev k r)
abbrev Coord := MvPolynomial I k ⧸ relations k r
abbrev morphism := Spec.map (CommRingCat.ofHom (ev k r).toRingHom)

theorem image_closure :
    closure (Set.range (fun x : PrimeSpectrum A => morphism k r x)) =
      PrimeSpectrum.zeroLocus (relations k r : Set (MvPolynomial I k)) := by
  change closure (Set.range (PrimeSpectrum.comap (ev k r).toRingHom)) = _
  apply Set.Subset.antisymm
  · apply closure_minimal _ (PrimeSpectrum.isClosed_zeroLocus _)
    rintro _ ⟨x,rfl⟩ p hp
    change ev k r p ∈ x.asIdeal
    rw [show ev k r p = 0 from hp]
    exact x.asIdeal.zero_mem
  · let z : PrimeSpectrum A := ⟨⊥, inferInstance⟩
    have hs : {PrimeSpectrum.comap (ev k r).toRingHom z} ⊆
        Set.range (PrimeSpectrum.comap (ev k r).toRingHom) :=
      Set.singleton_subset_iff.mpr (Set.mem_range_self z)
    apply Set.Subset.trans _ (closure_mono hs)
    rw [PrimeSpectrum.closure_singleton]
    intro x hx p hp
    apply hx
    exact (Ideal.mem_bot.mp (show ev k r p ∈ (⊥ : Ideal A) from hp))

abbrev value (i : I) := algebraMap A (FractionRing A) (r i)
abbrev E := IntermediateField.adjoin k (Set.range (value r))

def evaluated : MvPolynomial I k →ₐ[k] E k r :=
  aeval (fun i => (⟨value r i, IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩ :
    E k r))

theorem evaluated_val (p : MvPolynomial I k) :
    (evaluated k r p : FractionRing A) = algebraMap A (FractionRing A) (ev k r p) := by
  have he : (E k r).val.comp (evaluated k r) =
      (IsScalarTower.toAlgHom k A (FractionRing A)).comp (ev k r) := by
    ext i
    simp [evaluated, ev, value]
  exact DFunLike.congr_fun he p

def descend : Coord k r →ₐ[k] E k r :=
  Ideal.Quotient.liftₐ (relations k r) (evaluated k r) (by
    intro p hp
    apply Subtype.ext
    change (evaluated k r p : FractionRing A) = 0
    rw [evaluated_val, show ev k r p = 0 from hp, map_zero])

theorem descend_inj : Function.Injective (descend k r) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change ev k r p = 0
  apply IsFractionRing.injective A (FractionRing A)
  rw [← evaluated_val, map_zero]
  exact congrArg (fun y : E k r => (y : FractionRing A))
    (show evaluated k r p = 0 from hx)

local instance domain : IsDomain (Coord k r) :=
  Function.Injective.isDomain (descend k r) (descend_inj k r)

def extend : FractionRing (Coord k r) →ₐ[k] E k r :=
  { IsFractionRing.lift (g := (descend k r).toRingHom) (descend_inj k r) with
    commutes' := by
      intro a
      rw [IsScalarTower.algebraMap_apply k (Coord k r) (FractionRing (Coord k r))]
      exact (IsFractionRing.lift_algebraMap (g := (descend k r).toRingHom)
        (descend_inj k r) (algebraMap k (Coord k r) a)).trans ((descend k r).commutes a) }

abbrev generator (i : I) :=
  algebraMap (Coord k r) (FractionRing (Coord k r)) (Ideal.Quotient.mk (relations k r) (X i))

theorem extend_X (i : I) : (extend k r (generator k r i) : FractionRing A) = value r i := by
  have he : extend k r (generator k r i) = descend k r (Ideal.Quotient.mk (relations k r) (X i)) :=
    IsFractionRing.lift_algebraMap (g := (descend k r).toRingHom) (descend_inj k r) _
  rw [he]
  change (evaluated k r (X i) : FractionRing A) = _
  simp [evaluated_val, ev, value]

theorem onto : Function.Surjective (extend k r) := by
  let f := (E k r).val.comp (extend k r)
  have incl : E k r ≤ f.fieldRange := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨generator k r i, extend_X k r i⟩
  intro y
  obtain ⟨z,hz⟩ := incl y.property
  exact ⟨z, Subtype.ext hz⟩

def fieldIso : FractionRing (Coord k r) ≃ₐ[k] E k r :=
  AlgEquiv.ofBijective (extend k r) ⟨(extend k r).injective, onto k r⟩

theorem fieldIso_X (i : I) :
    (fieldIso k r (generator k r i) : FractionRing A) = algebraMap A (FractionRing A) (r i) :=
  extend_X k r i

end Q473.AffImage2832
