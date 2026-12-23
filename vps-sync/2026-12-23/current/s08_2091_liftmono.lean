import Mathlib

namespace Q473.LiftMono2091
open Polynomial

variable {A K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K]
  [IsFractionRing A K]

def Cleared (q : A) (p : K[X]) : Prop :=
  ∀ n : ℕ, ∃ a : A, algebraMap A K a = algebraMap A K q * p.coeff n

theorem liftMono {ι : Type*} (q : A) (hq : q ≠ 0)
    (f : K[X]) (hf : f.Monic) (p : ι → K[X])
    (cf : Cleared q f) (cp : ∀ i, Cleared q (p i)) :
    ∃ j : Localization.Away q →+* K, Function.Injective j ∧
      (∀ a : A, j (algebraMap A (Localization.Away q) a) = algebraMap A K a) ∧
      ∃ g : Polynomial (Localization.Away q), ∃ e : ι → Polynomial (Localization.Away q),
        g.Monic ∧ g.map j = f ∧ (∀ i, (e i).map j = p i) ∧
        (∀ n, j (g.coeff n) = f.coeff n) ∧
        (∀ i n, j ((e i).coeff n) = (p i).coeff n) := by
  classical
  have inj := IsFractionRing.injective A K
  have nq : algebraMap A K q ≠ 0 :=
    fun h => hq (inj (h.trans (_root_.map_zero _).symm))
  let j : Localization.Away q →+* K :=
    IsLocalization.Away.lift q (isUnit_iff_ne_zero.mpr nq)
  have ja (a : A) : j (algebraMap A (Localization.Away q) a) = algebraMap A K a :=
    IsLocalization.Away.lift_eq _ _ _
  have ji : Function.Injective j := by
    intro x y he
    obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj (Submonoid.powers q) (x-y)
    change (x-y) * algebraMap A (Localization.Away q) s.val =
      algebraMap A (Localization.Away q) a at hs
    have h := congrArg j hs
    rw [_root_.map_mul, _root_.map_sub, he, sub_self, zero_mul, ja] at h
    have az : a = 0 := inj (h.symm.trans (_root_.map_zero _).symm)
    rw [az, _root_.map_zero] at hs
    exact sub_eq_zero.mp ((IsLocalization.map_units (Localization.Away q) s).mul_left_inj.mp
      (hs.trans (zero_mul _).symm))
  have lift (b : K[X]) (cb : Cleared q b) :
      ∃ c : Polynomial (Localization.Away q), c.map j = b := by
    choose a ha using cb
    let z (n : ℕ) := IsLocalization.Away.invSelf q *
      algebraMap A (Localization.Away q) (a n)
    have hz (n : ℕ) : j (z n) = b.coeff n := by
      apply mul_left_cancel₀ nq
      calc
        algebraMap A K q * j (z n) =
            j (algebraMap A (Localization.Away q) q * z n) := by
              rw [_root_.map_mul j (algebraMap A (Localization.Away q) q) (z n), ja q]
        _ = b.coeff n * algebraMap A K q := by
          unfold z
          rw [← mul_assoc, IsLocalization.Away.mul_invSelf, one_mul, ja, ha, mul_comm]
        _ = algebraMap A K q * b.coeff n := mul_comm _ _
    refine ⟨∑ n ∈ b.support, C (z n) * X ^ n, ?_⟩
    change mapRingHom j (∑ n ∈ b.support, C (z n) * X ^ n) = b
    rw [_root_.map_sum]
    calc
      _ = ∑ n ∈ b.support, C (b.coeff n) * X ^ n := by
        apply Finset.sum_congr rfl
        intro n _
        rw [_root_.map_mul, _root_.map_pow]
        change Polynomial.map j (C (z n)) * (Polynomial.map j X) ^ n = _
        rw [map_C, map_X, hz]
      _ = b := b.as_sum_support_C_mul_X_pow.symm
  obtain ⟨g,hg⟩ := lift f cf
  choose e he using fun i => lift (p i) (cp i)
  refine ⟨j,ji,ja,g,e,?_,hg,he,?_,?_⟩
  · change g.leadingCoeff = 1
    apply ji
    rw [_root_.map_one, leadingCoeff, ← coeff_map, ← natDegree_map_eq_of_injective ji, hg]
    exact hf
  · intro n
    rw [← coeff_map, hg]
  · intro i n
    rw [← coeff_map, he]
end Q473.LiftMono2091
