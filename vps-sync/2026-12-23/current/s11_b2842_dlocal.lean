import Mathlib

namespace Q473.S11.DLocal

open KaehlerDifferential

variable (k : Type*) [CommRing k] {A : Type*} [CommRing A] [Algebra k A]
    (p : Ideal A) [p.IsPrime]

local notation "Bₚ" => Localization.AtPrime p

theorem localizes :
    IsLocalizedModule p.primeCompl (KaehlerDifferential.map k k A Bₚ) := by
  infer_instance

theorem differential_fraction (a : A) (s : p.primeCompl) :
    D k Bₚ (IsLocalization.mk' Bₚ a s) =
      IsLocalization.mk' Bₚ (1 : A) s •
        (KaehlerDifferential.map k k A Bₚ (D k A a) -
          IsLocalization.mk' Bₚ a s •
            KaehlerDifferential.map k k A Bₚ (D k A (s : A))) := by
  rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D]
  have h := congrArg (D k Bₚ) (IsLocalization.mk'_spec' Bₚ a s)
  rw [Derivation.leibniz] at h
  rw [← h, add_sub_cancel_right, ← mul_smul,
    IsLocalization.mk'_spec, map_one, one_smul]

end Q473.S11.DLocal
