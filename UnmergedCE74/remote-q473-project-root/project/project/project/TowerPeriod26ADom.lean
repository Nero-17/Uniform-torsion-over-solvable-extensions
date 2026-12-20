import TowerPeriod25Fiber

namespace Q473Plus.Cad
open MvPolynomial

variable {k S ι : Type} [Field k] [CommRing S] [Algebra k S]

noncomputable def cadConeIdeal (k : Type) [Field k] [Algebra k S] (z : ι → S) :
    Ideal (MvPolynomial ι k) :=
  RingHom.ker (aeval (fun i => Polynomial.X * Polynomial.C (z i))).toRingHom

instance cadConeIdeal_prime [IsDomain S] (z : ι → S) :
    (cadConeIdeal k z).IsPrime := by
  let f : MvPolynomial ι k →ₐ[k] Polynomial S :=
    aeval (fun i => Polynomial.X * Polynomial.C (z i))
  refine ⟨?_, ?_⟩
  · intro ht
    have h : (1 : MvPolynomial ι k) ∈ cadConeIdeal k z := ht.symm ▸ Submodule.mem_top
    change f 1 = 0 at h
    exact one_ne_zero ((map_one f).symm.trans h)
  · intro a b h
    change f (a * b) = 0 at h
    change f a = 0 ∨ f b = 0
    exact mul_eq_zero.mp ((map_mul f a b).symm.trans h)

private theorem cadCone_scale (z : ι → S) {p : MvPolynomial ι k} {d : ℕ}
    (hp : p.IsHomogeneous d) :
    aeval (fun i => Polynomial.X * Polynomial.C (z i)) p =
      Polynomial.C (aeval z p) * Polynomial.X ^ d := by
  classical
  simp only [aeval_def, eval₂_eq, map_sum, map_mul, map_prod, map_pow,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  rw [hp.degree_eq_sum_deg_support hm]
  change Polynomial.C (algebraMap k S (p.coeff m)) * _ = _
  ac_rfl

private theorem cadCone_coeff (z : ι → S) (p : MvPolynomial ι k) (d : ℕ) :
    (aeval (fun i => Polynomial.X * Polynomial.C (z i)) p).coeff d =
      aeval z (homogeneousComponent d p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m r =>
    have h : (monomial m r).IsHomogeneous m.degree := isHomogeneous_monomial r rfl
    rw [cadCone_scale z h, Polynomial.coeff_C_mul_X_pow, homogeneousComponent_of_mem h]
    by_cases he : d = m.degree
    · simp [he]
    · simp [he]
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add, map_add]

theorem cadCone_dom (z : ι → S) (p : MvPolynomial ι k) (d : ℕ)
    (hp : p.IsHomogeneous d) : aeval z p = 0 ↔ p ∈ cadConeIdeal k z := by
  change _ ↔ aeval (fun i => Polynomial.X * Polynomial.C (z i)) p = 0
  constructor
  · intro h
    rw [cadCone_scale z hp, h, map_zero, zero_mul]
  · intro h
    have hc := cadCone_coeff z p d
    rw [h, Polynomial.coeff_zero, homogeneousComponent_eq_self hp] at hc
    exact hc.symm

theorem cadCone_hom (z : ι → S) (p : MvPolynomial ι k) (hp : p ∈ cadConeIdeal k z)
    (d : ℕ) : homogeneousComponent d p ∈ cadConeIdeal k z := by
  apply (cadCone_dom z _ d (homogeneousComponent_isHomogeneous d p)).mp
  change aeval (fun i => Polynomial.X * Polynomial.C (z i)) p = 0 at hp
  rw [← cadCone_coeff, hp, Polynomial.coeff_zero]

theorem cadCone_eqs (z : ι → S) (p : MvPolynomial ι k) (hp : p ∈ cadConeIdeal k z) :
    aeval z p = 0 := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum]
  exact Finset.sum_eq_zero fun d _ =>
    (cadCone_dom z _ d (homogeneousComponent_isHomogeneous d p)).mpr (cadCone_hom z p hp d)

theorem cadCone_chart (z : ι → S) (b : ι) (hb : z b ≠ 0) :
    X b ∉ cadConeIdeal k z := by
  intro h
  apply hb
  simpa using cadCone_eqs z _ h

end Q473Plus.Cad
