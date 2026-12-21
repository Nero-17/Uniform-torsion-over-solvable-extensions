import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked

noncomputable def primeIntervalNative46 {R : Type*} [CommRing R]
    (x : PrimeSpectrum R) : PrimeSpectrum (R ⧸ x.asIdeal) ≃o Set.Ici x := by
  let f := Ideal.Quotient.mk x.asIdeal
  let back : Set.Ici x → PrimeSpectrum (R ⧸ x.asIdeal) :=
    fun y => PrimeSpectrum.comap (Ideal.Quotient.factor
      (show x.asIdeal ≤ y.val.asIdeal from y.property))
      (⟨⊥,inferInstance⟩ : PrimeSpectrum (R ⧸ y.val.asIdeal))
  have hb (y : Set.Ici x) (r : R) : f r ∈ (back y).asIdeal ↔ r ∈ y.val.asIdeal := by
    change Ideal.Quotient.mk y.val.asIdeal r = 0 ↔ _
    exact Ideal.Quotient.eq_zero_iff_mem
  let front : PrimeSpectrum (R ⧸ x.asIdeal) → Set.Ici x :=
    fun z => ⟨PrimeSpectrum.comap f z,by
      intro r hr
      change f r ∈ z.asIdeal
      rw [show f r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr]
      exact z.asIdeal.zero_mem⟩
  refine { toFun := front, invFun := back, left_inv := ?_, right_inv := ?_,
           map_rel_iff' := ?_ }
  · intro z
    apply PrimeSpectrum.ext
    ext a
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact hb (front z) r
  · intro y
    apply Subtype.ext
    apply PrimeSpectrum.ext
    ext r
    exact hb y r
  · intro z w
    constructor
    · intro h a ha
      obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
      exact (show (front z).val.asIdeal ≤ (front w).val.asIdeal from h) (show r ∈ (front z).val.asIdeal from ha)
    · intro h r hr
      exact (show z.asIdeal ≤ w.asIdeal from h) (show f r ∈ z.asIdeal from hr)

theorem pointDimNative46 {R : Type*} [CommRing R] (I : Ideal R) (x : PrimeSpectrum (R ⧸ I)) :
    ringKrullDim ((R ⧸ I) ⧸ x.asIdeal) ≤
      ringKrullDim (R ⧸ x.asIdeal.comap (Ideal.Quotient.mk I)) := by
  let f := (Ideal.Quotient.mk x.asIdeal).comp (Ideal.Quotient.mk I)
  let g := Ideal.Quotient.lift (x.asIdeal.comap (Ideal.Quotient.mk I)) f (by
    intro r hr
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hr)
  apply ringKrullDim_le_of_surjective g
  intro z
  obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective s
  exact ⟨Ideal.Quotient.mk _ r,rfl⟩

#print axioms primeIntervalNative46
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
