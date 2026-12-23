import Mathlib

namespace Q473.CE74.SwapClear

/-- Ordered product with an initial factor X. -/
def prod {A : Type*} [Ring A] (X c : A) : List ℕ → A
  | [] => X
  | m :: ms => prod X c ms * ((m^2 : ℕ) • X^2 - c)

lemma prod_map {A B : Type*} [Ring A] [Ring B] (f : A →+* B)
    (X c : A) (l : List ℕ) :
    f (prod X c l) = prod (f X) (f c) l := by
  induction l with
  | nil => rfl
  | cons m ms ih => simp only [prod, map_mul, ih, map_sub, map_nsmul, map_pow]

variable {n : ℕ}
abbrev Mat (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R

lemma scale {K : Type*} [Field K] (a : K) (X : Mat n K) (l : List ℕ) :
    prod (a • X) (a^2 • (1 : Mat n K)) l =
      (a * (a^2)^l.length) • prod X 1 l := by
  induction l with
  | nil => simp [prod]
  | cons m ms ih =>
    have h : (m^2 : ℕ) • (a • X)^2 - a^2 • (1 : Mat n K) =
        a^2 • ((m^2 : ℕ) • X^2 - 1) := by
      rw [smul_sub, ← smul_comm (m^2 : ℕ) (a^2)]
      simp only [pow_two, smul_mul_assoc, mul_smul_comm, smul_smul]
    simp only [prod, ih, h]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul,
      List.length_cons, pow_succ (a^2), mul_assoc]

def indices (g : ℕ) := ((List.range (2*g+1)).drop 2).reverse

def F {K : Type*} [Field K] (X : Mat n K) (g : ℕ) :=
  prod X 1 (indices g)

lemma reduce {K : Type*} [Field K] (T : Mat n ℤ) (d : ℤ)
    (hd : (d : K) ≠ 0) (g : ℕ) :
    (Int.castRingHom K).mapMatrix (prod T (d^2 • (1 : Mat n ℤ)) (indices g)) = 0 ↔
      F ((d : K)⁻¹ • (Int.castRingHom K).mapMatrix T) g = 0 := by
  let Y := (Int.castRingHom K).mapMatrix T
  have hc : (d^2 : ℤ) • (1 : Mat n K) = (d : K)^2 • (1 : Mat n K) := by
    ext i j
    simp only [Matrix.smul_apply, zsmul_eq_mul, Int.cast_pow, smul_eq_mul]
  have hs := scale (d : K) ((d : K)⁻¹ • Y) (indices g)
  rw [smul_inv_smul₀ hd] at hs
  rw [prod_map, map_zsmul, map_one, hc]
  change prod Y _ _ = 0 ↔ prod ((d : K)⁻¹ • Y) 1 (indices g) = 0
  rw [hs, smul_eq_zero]
  simp [hd]

theorem s07_1939_swap_clear {L : Type*} [Field L] (T : Mat n ℤ)
    (d : ℤ) (hd : d ≠ 0) (hdL : (d : L) ≠ 0) (g : ℕ)
    (hq : F ((d : ℚ)⁻¹ • (Int.castRingHom ℚ).mapMatrix T) g = 0) :
    prod T ((d^2 : ℤ) • (1 : Mat n ℤ)) (indices g) = 0 ∧
      F ((d : L)⁻¹ • (Int.castRingHom L).mapMatrix T) g = 0 := by
  have h := (reduce (K := ℚ) T d (by exact_mod_cast hd) g).mpr hq
  have hz : prod T ((d^2 : ℤ) • (1 : Mat n ℤ)) (indices g) = 0 := by
    ext i j
    have hij := congrArg (fun M : Mat n ℚ => M i j) h
    change ((prod T ((d^2 : ℤ) • (1 : Mat n ℤ)) (indices g) i j : ℤ) : ℚ) = 0 at hij
    rw [Matrix.zero_apply]
    exact_mod_cast hij
  refine ⟨hz, (reduce T d hdL g).mp ?_⟩
  rw [hz, map_zero]

end Q473.CE74.SwapClear

