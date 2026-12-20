import Mathlib

namespace Q473Plus.Cad
open MvPolynomial

variable {k ι : Type} [Field k]

theorem projective_ratio_ne_zero
    (I : Ideal (MvPolynomial ι k)) [I.IsPrime]
    (P : MvPolynomial ι k) (i : ι) (n : ℕ)
    (hP : P ∉ I) (hi : X i ∉ I) :
    algebraMap (MvPolynomial ι k ⧸ I)
        (FractionRing (MvPolynomial ι k ⧸ I)) (Ideal.Quotient.mk I P) /
      (algebraMap (MvPolynomial ι k ⧸ I)
        (FractionRing (MvPolynomial ι k ⧸ I)) (Ideal.Quotient.mk I (X i))) ^ n ≠ 0 := by
  have hinj := IsFractionRing.injective
    (MvPolynomial ι k ⧸ I) (FractionRing (MvPolynomial ι k ⧸ I))
  have hmkP : Ideal.Quotient.mk I P ≠ 0 :=
    fun h => hP (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hmkX : Ideal.Quotient.mk I (X i) ≠ 0 :=
    fun h => hi (Ideal.Quotient.eq_zero_iff_mem.mp h)
  apply div_ne_zero
  · intro h
    exact hmkP (hinj (h.trans (map_zero _).symm))
  · apply pow_ne_zero
    intro h
    exact hmkX (hinj (h.trans (map_zero _).symm))

theorem chart_vanishing_ratio
    (I : Ideal (MvPolynomial ι k)) [I.IsPrime]
    (i : ι) (hi : X i ∉ I)
    (nd : ∃ (G : MvPolynomial ι k) (e : ℕ), G.IsHomogeneous e ∧ G ∉ I ∧
      ∀ v : ι → k, (v ≠ 0 ∧ ∀ f ∈ I, aeval v f = 0) → aeval v G = 0) :
    ∃ (G : MvPolynomial ι k) (e : ℕ), G.IsHomogeneous e ∧
      algebraMap (MvPolynomial ι k ⧸ I)
        (FractionRing (MvPolynomial ι k ⧸ I)) (Ideal.Quotient.mk I G) /
      (algebraMap (MvPolynomial ι k ⧸ I)
        (FractionRing (MvPolynomial ι k ⧸ I)) (Ideal.Quotient.mk I (X i))) ^ e ≠ 0 ∧
      ∀ v : ι → k, v i ≠ 0 → (∀ f ∈ I, aeval v f = 0) →
        aeval v G / (v i)^e = 0 := by
  obtain ⟨G,e,hdeg,hG,hvan⟩ := nd
  refine ⟨G,e,hdeg,projective_ratio_ne_zero I G i e hG hi,?_⟩
  intro v hv hI
  have hv' : v ≠ 0 := fun he => hv (congrFun he i)
  rw [hvan v ⟨hv',hI⟩,zero_div]

end Q473Plus.Cad
