import Q473Plus.Cad.CoverLang

namespace Q473Plus.Cad

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {R S X : Type*} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S]
  [Algebra R S] [Module.Finite R S]

/-- Pull back a single nonzero vanishing function. The coordinate ring
of the target embeds in the localization defining the rational map.
The numerator also vanishes off the principal domain after multiplication
by its defining function. No uniform degree estimate is used. -/
theorem principal_cover_non_dense
    {T : Type*} [CommRing T] (P : T) (hP : P ≠ 0)
    (a b : S) (hb : b ≠ 0)
    (F : Type*) [Field F] (ι : S →+* F) (q : T →+* F)
    (hq : Function.Injective q) (hfrac : ι a = q P * ι b)
    (base : X → R →+* k) (Z : ℕ → Set X)
    (hz : ∀ r : R, r ≠ 0 → ∃ n, ∀ x, base x r = 0 → x ∈ Z n)
    (lift : X → Prop)
    (hl : ∀ x, lift x → ∃ y : S →+* k,
      (∀ r, y (algebraMap R S r) = base x r) ∧
      (y b ≠ 0 → ∃ z : T →+* k, z P = 0 ∧ y a = z P * y b))
    (hi : Function.Injective ι) :
    ∃ n, ∀ x, lift x → x ∈ Z n := by
  have ha : a ≠ 0 := by
    intro he
    rw [he, map_zero] at hfrac
    rcases mul_eq_zero.mp hfrac.symm with h | h
    · exact hP (hq (h.trans (map_zero q).symm))
    · exact hb (hi (h.trans (map_zero ι).symm))
  obtain ⟨r, hr, hvan⟩ :=
    finite_cover_zero (k := k) (R := R) (a * b) (mul_ne_zero ha hb)
  obtain ⟨n, hn⟩ := hz r hr
  refine ⟨n, fun x hx => hn x ?_⟩
  obtain ⟨y, hy, hz'⟩ := hl x hx
  rw [← hy r]
  apply hvan
  rw [map_mul]
  by_cases hyb : y b = 0
  · rw [hyb, mul_zero]
  obtain ⟨z, hzp, hya⟩ := hz' hyb
  rw [hya, hzp, zero_mul, zero_mul]

end Q473Plus.Cad
