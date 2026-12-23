import Mathlib

noncomputable section
namespace Q473.S06Tate

variable (p : ℕ) [Fact p.Prime] {ι : Type*}

def diagonal (d : ι → ℕ) : (ι → ℤ_[p]) →+ (ι → ℤ_[p]) where
  toFun x i := d i * x i
  map_zero' := by funext i; simp
  map_add' := by intro x y; funext i; simp [mul_add]

def reduce (d : ι → ℕ) :
    (ι → ℤ_[p]) →+ (∀ i, ZMod (p ^ (d i).factorization p)) where
  toFun x i := PadicInt.toZModPow ((d i).factorization p) (x i)
  map_zero' := by funext i; simp
  map_add' := by intro x y; funext i; simp

lemma coordinate (n : ℕ) (hn : n ≠ 0) (x : ℤ_[p]) :
    PadicInt.toZModPow (n.factorization p) x = 0 ↔ (n : ℤ_[p]) ∣ x := by
  have hp : Nat.Prime p := Fact.out
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  obtain ⟨m, hm⟩ := (hp.pow_dvd_iff_le_factorization hn).mpr
    (le_refl (n.factorization p))
  have hu : IsUnit (m : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, hp.coprime_iff_not_dvd]
    intro h
    apply Nat.pow_succ_factorization_not_dvd hn hp
    rw [pow_succ]
    exact
      (Nat.mul_dvd_mul_left _ h).trans (dvd_of_eq hm.symm)
  have he : (n : ℤ_[p]) = (p : ℤ_[p]) ^ n.factorization p * m := by
    exact_mod_cast hm
  rw [he]
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := (isUnit_iff_dvd_one.mp hu)
    exact ⟨z * y, by rw [mul_assoc, ← mul_assoc (m : ℤ_[p]), ← hz, one_mul]⟩
  · exact dvd_trans (dvd_mul_right _ _)

theorem card_cokernel [Fintype ι] (d : ι → ℕ) (hd : ∀ i, d i ≠ 0) :
    Nat.card ((ι → ℤ_[p]) ⧸ (diagonal p d).range) =
      p ^ ((∏ i, d i).factorization p) := by
  classical
  have hs : Function.Surjective (reduce p d) := by
    intro y
    refine ⟨fun i => ((y i).val : ℤ_[p]), ?_⟩
    funext i
    change PadicInt.toZModPow ((d i).factorization p) ((y i).val : ℤ_[p]) = y i
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hk : (diagonal p d).range = (reduce p d).ker := by
    apply AddSubgroup.ext
    intro x
    change (∃ y, diagonal p d y = x) ↔ reduce p d x = 0
    constructor
    · rintro ⟨y, rfl⟩
      funext i
      exact (coordinate p (d i) (hd i) _).mpr ⟨y i, rfl⟩
    · intro h
      have hx : ∀ i, ∃ z : ℤ_[p], x i = (d i : ℤ_[p]) * z :=
        fun i => (coordinate p (d i) (hd i) (x i)).mp (congrFun h i)
      choose z hz using hx
      exact ⟨z, funext fun i => (hz i).symm⟩
  rw [hk, Nat.card_congr
    (QuotientAddGroup.quotientKerEquivOfSurjective (reduce p d) hs).toEquiv,
    Nat.card_pi, Nat.factorization_prod_apply (fun i _ => hd i)]
  simp only [Nat.card_eq_fintype_card, ZMod.card, Finset.prod_pow_eq_pow_sum]

end Q473.S06Tate
