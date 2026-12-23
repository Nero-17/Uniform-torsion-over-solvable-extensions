import Mathlib

namespace Q473.LocalQuotLength
noncomputable section
open IsLocalRing

variable {R : Type*} [CommRing R] (f : R)

abbrev D := R ⧸ Ideal.span ({f} : Set R)

variable (p : PrimeSpectrum (D f))

abbrev q : PrimeSpectrum R :=
  PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span ({f} : Set R))) p

abbrev S := Localization.AtPrime (q f p).asIdeal
abbrev T := Localization.AtPrime p.asIdeal

noncomputable def comparison :
    { e : T f p ≃+* (S f p ⧸ Ideal.span ({algebraMap R (S f p) f} : Set (S f p))) //
      ∀ r : R, e (algebraMap (D f) (T f p) (Ideal.Quotient.mk _ r)) =
        Ideal.Quotient.mk _ (algebraMap R (S f p) r) } := by
  let I := Ideal.span ({f} : Set R)
  let J := I.map (algebraMap R (S f p))
  have hM : Algebra.algebraMapSubmonoid (D f) (q f p).asIdeal.primeCompl =
      p.asIdeal.primeCompl :=
    Ideal.map_primeCompl_comap_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective p.asIdeal
  letI : IsLocalization p.asIdeal.primeCompl (S f p ⧸ J) := by
    rw [← hM]
    exact inferInstanceAs (IsLocalization
      (Algebra.algebraMapSubmonoid (R ⧸ I) (q f p).asIdeal.primeCompl)
      (S f p ⧸ I.map (algebraMap R (S f p))))
  let a := IsLocalization.algEquiv p.asIdeal.primeCompl (T f p) (S f p ⧸ J)
  have hJ : J = Ideal.span ({algebraMap R (S f p) f} : Set (S f p)) := by
    unfold J I
    rw [Ideal.map_span, Set.image_singleton]
  refine ⟨a.toRingEquiv.trans (Ideal.quotEquivOfEq hJ), ?_⟩
  intro r
  change Ideal.quotEquivOfEq hJ
    (a (algebraMap (D f) (T f p) (Ideal.Quotient.mk I r))) = _
  exact congrArg (Ideal.quotEquivOfEq hJ) (a.commutes (Ideal.Quotient.mk I r))

theorem self_length_equiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Module.length A A = Module.length B B := by
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso e.idealComapOrderIso.symm

theorem self_length [IsDomain (S f p)] [IsDiscreteValuationRing (S f p)]
    (π : S f p) (hπ : maximalIdeal (S f p) = Ideal.span {π})
    (u : (S f p)ˣ) (e : ℕ) (hf : algebraMap R (S f p) f = (u : S f p) * π ^ e) :
    Module.length (T f p) (T f p) = (e : ℕ∞) := by
  have h : Ideal.span ({algebraMap R (S f p) f} : Set (S f p)) =
      maximalIdeal (S f p) ^ e := by
    rw [hf, Ideal.span_singleton_mul_left_unit u.isUnit, hπ, Ideal.span_singleton_pow]
  let a := (comparison f p).val.trans (Ideal.quotEquivOfEq h)
  rw [self_length_equiv a]
  exact (Module.length_eq_of_surjective (S := S f p)
    (R := S f p ⧸ maximalIdeal (S f p) ^ e)
    (M := S f p ⧸ maximalIdeal (S f p) ^ e) Ideal.Quotient.mk_surjective).symm.trans
      (IsDiscreteValuationRing.length_quotient_pow_maximalIdeal (S f p) e)

end
end Q473.LocalQuotLength
