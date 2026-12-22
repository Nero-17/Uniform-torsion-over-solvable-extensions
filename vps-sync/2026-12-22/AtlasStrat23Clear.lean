import AtlasStrat23Support

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open MvPolynomial
set_option maxHeartbeats 450000
variable {K B T : Type} [Field K]
variable (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)

noncomputable def originalMap :=
  (Ideal.Quotient.mkₐ K (chartIdeal E g)).comp
    (rename (some : B ⊕ T → Option (B ⊕ T)))

theorem chartInverse :
    Ideal.Quotient.mk (chartIdeal E g) (X none) * originalMap E g g = 1 := by
  let r := Ideal.Quotient.mk (chartIdeal E g)
  have mem : X none * rename some g - 1 ∈ chartIdeal E g :=
    Ideal.subset_span (Set.mem_insert _ _)
  have z : r (X none * rename some g - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr mem
  rw [map_sub, map_mul, map_one] at z
  exact sub_eq_zero.mp z

theorem clearAbstract {R : Type} [CommRing R]
    (r : MvPolynomial (Option (B ⊕ T)) K →+* R)
    (f : MvPolynomial (B ⊕ T) K →+* R)
    (agree : ∀ a, r (rename some a) = f a)
    (unit : r (X none) * f g = 1)
    (p : MvPolynomial (Option (B ⊕ T)) K) :
    ∃ (n : ℕ) (q : MvPolynomial (B ⊕ T) K), f g ^ n * r p = f q := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0,C a,?_⟩
    rw [pow_zero,one_mul]
    rw [← agree,rename_C]
  | add p v hp hv =>
    obtain ⟨n,q,hq⟩ := hp
    obtain ⟨m,w,hw⟩ := hv
    refine ⟨n+m,g^m*q + g^n*w,?_⟩
    rw [map_add, mul_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hq, ← hw, pow_add]
    congr 1 <;> ac_rfl
  | mul_X p i hp =>
    obtain ⟨n,q,hq⟩ := hp
    cases i with
    | none =>
      refine ⟨n+1,q,?_⟩
      rw [map_mul,pow_succ,← hq]
      calc
        _ = (f g ^ n * r p) * (r (X none) * f g) := by ac_rfl
        _ = _ := by rw [unit,mul_one]
    | some i =>
      refine ⟨n,q * X i,?_⟩
      rw [map_mul,← mul_assoc,hq,map_mul]
      rw [← agree (X i),rename_X]

theorem clearPolynomial (p : MvPolynomial (Option (B ⊕ T)) K) :
    ∃ (n : ℕ) (q : MvPolynomial (B ⊕ T) K),
      originalMap E g g ^ n * Ideal.Quotient.mk (chartIdeal E g) p = originalMap E g q :=
  clearAbstract g (Ideal.Quotient.mk (chartIdeal E g)) (originalMap E g).toRingHom
    (fun _ => rfl) (chartInverse E g) p

theorem clearChartElement (s : MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) :
    ∃ (n : ℕ) (q : MvPolynomial (B ⊕ T) K),
      originalMap E g g ^ n * s = originalMap E g q ∧
      (s ≠ 0 → q ≠ 0) ∧
      ∀ I : Ideal (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g),
        s ∈ I ↔ originalMap E g q ∈ I := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective s
  obtain ⟨n,q,hq⟩ := clearPolynomial E g p
  let r := Ideal.Quotient.mk (chartIdeal E g)
  have back : r (X none) ^ n * originalMap E g q = r p := by
    rw [← hq,← mul_assoc,← mul_pow,show r (X none) * originalMap E g g = 1 from chartInverse E g,
      one_pow,one_mul]
  refine ⟨n,q,hq,?_,?_⟩
  · intro hs h
    rw [h,map_zero,mul_zero] at back
    exact hs back.symm
  · intro I
    constructor
    · intro h
      rw [← hq]
      exact I.mul_mem_left _ h
    · intro h
      exact back ▸ I.mul_mem_left (r (X none) ^ n) h

#print axioms clearChartElement
end Q473Plus.Effect.FiniteProof.Strat23Support
