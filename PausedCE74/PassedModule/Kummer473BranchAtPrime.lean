import Kummer473BranchTransport

namespace Q473.Kummer473

theorem branchAtPrime473 {R : Type} [CommRing R] (M : Ideal R) [M.IsPrime]
    (P : Ideal R) (hp : P.IsPrime) (hle : P ≤ M)
    (B : Type) [CommRing B] [Algebra R B] [IsLocalization M.primeCompl B] :
    (P.map (algebraMap R B)).IsPrime ∧
      (P.map (algebraMap R B)).comap (algebraMap R B) = P := by
  letI : P.IsPrime := hp
  let f := (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))).comp (Ideal.Quotient.mk P)
  have hz (x : R) : f x = 0 ↔ x ∈ P := by
    change algebraMap (R ⧸ P) (FractionRing (R ⧸ P)) (Ideal.Quotient.mk P x) = 0 ↔ _
    rw [← map_zero (algebraMap (R ⧸ P) (FractionRing (R ⧸ P))),
      (IsFractionRing.injective (R ⧸ P) (FractionRing (R ⧸ P))).eq_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hu : ∀ m : M.primeCompl, IsUnit (f m) := by
    intro m
    exact isUnit_iff_ne_zero.mpr fun h => m.property (hle ((hz m).mp h))
  let l : B →+* FractionRing (R ⧸ P) := IsLocalization.lift hu
  have hl (x : R) : l (algebraMap R B x) = f x := IsLocalization.lift_eq hu x
  have hk : P.map (algebraMap R B) = RingHom.ker l := by
    apply le_antisymm
    · apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      change l (algebraMap R B x) = 0
      exact (hl x).trans ((hz x).mpr hx)
    · intro b hb
      obtain ⟨⟨x, m⟩, he⟩ := IsLocalization.surj M.primeCompl b
      change b * algebraMap R B (m : R) = algebraMap R B x at he
      have hx : x ∈ P := (hz x).mp (by
        rw [← hl, ← he, map_mul, RingHom.mem_ker.mp hb, zero_mul])
      obtain ⟨u, eu⟩ := IsLocalization.map_units B m
      rw [← eu] at he
      have hm : algebraMap R B x ∈ P.map (algebraMap R B) :=
        Ideal.mem_map_of_mem _ hx
      have h := (P.map (algebraMap R B)).mul_mem_left (↑(u⁻¹) : B) hm
      rw [← he, mul_comm (↑(u⁻¹) : B), mul_assoc, Units.mul_inv, mul_one] at h
      exact h
  rw [hk]
  refine ⟨?_, ?_⟩
  · exact (Ideal.isPrime_bot : (⊥ : Ideal (FractionRing (R ⧸ P))).IsPrime).comap l
  ext x
  change l (algebraMap R B x) = 0 ↔ x ∈ P
  rw [hl, hz]

theorem branchMinimalAtPrime473 {R : Type} [CommRing R] (M : Ideal R) [M.IsPrime]
    (P : Ideal R) (hp : P.IsPrime) (hle : P ≤ M) (x : R) (hx : x ∈ P)
    (hmin : ∀ J : Ideal R, J.IsPrime → x ∈ J → J ≤ P → P ≤ J)
    (B : Type) [CommRing B] [Algebra R B] [IsLocalization M.primeCompl B] :
    (P.map (algebraMap R B)).IsPrime ∧ algebraMap R B x ∈ P.map (algebraMap R B) ∧
      ∀ K : Ideal B, K.IsPrime → algebraMap R B x ∈ K →
        K ≤ P.map (algebraMap R B) → P.map (algebraMap R B) ≤ K := by
  obtain ⟨h, hc⟩ := branchAtPrime473 M P hp hle B
  exact branchMinimalTransport473 (algebraMap R B) x P hx hmin hc h

end Q473.Kummer473
