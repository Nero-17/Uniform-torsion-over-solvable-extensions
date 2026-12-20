import Vol473Boundary
import Vol473Marked

namespace Q473Plus.Cad
open scoped Classical

theorem vol473OrderOfMonomials {A R T : Type*} [CommRing A] [CommRing R]
    {I : Type*} [Fintype I] (φ : A →+* R) (z : R) (f : T → R)
    (m e l d : ℕ) (ε s : ℝ) (finite marked : Prop)
    (hε : 0 < ε) (he : 1 ≤ (e : ℝ)) (hs : 0 < s)
    (x : I → R) (v : I → ℕ) (u : R) (J : Ideal A) (y : T → A)
    (ray : ∀ i, z ^ (e * v i) ∣ x i)
    (clear : (l : ℝ) = m * ε)
    (short : finite → ε * ((∑ i, v i : ℕ) : ℝ) < 1 →
      (d : ℝ) * s = m ∧ z ^ e ∣ u)
    (branch : marked → ∀ a ∈ J, z ^ e ∣ φ a)
    (vanish : marked → ∀ t, y t ∈ J ^ m)
    (rule : ε * ((∑ i, v i : ℕ) : ℝ) < 1 →
      (if finite then (e : ℝ) < s else ε * e * ((∑ i, v i : ℕ) : ℝ) < 1) → marked)
    (chart : ∀ t, (∏ i, x i) ^ l * u ^ d * φ (y t) ∣ f t) :
    vol473LocalOrder z f m := by
  let w : ℝ := ((∑ i, v i : ℕ) : ℝ)
  refine vol473OrderOfFactors z f m ε e s w finite marked hε he hs
    (Nat.cast_nonneg _) rule (l * (e * ∑ i, v i))
    (if finite ∧ ε * w < 1 then d * e else 0)
    (if marked then m * e else 0) ?_ ?_ ?_ ?_
  · unfold w
    rw [Nat.cast_mul, Nat.cast_mul, clear]
    exact le_of_eq (by ring)
  · intro hf hw
    rw [ite_eq_left ⟨hf, hw⟩, Nat.cast_mul, ← (short hf hw).1]
    exact le_of_eq (by field_simp)
  · intro hm
    rw [ite_eq_left hm, Nat.cast_mul]
  · intro t
    refine ⟨_, _, _, vol473Boundary z x v e l ray, ?_, ?_, chart t⟩
    · split
      · rename_i h
        rw [Nat.mul_comm, pow_mul]
        exact pow_dvd_pow_of_dvd (short h.1 h.2).2 d
      · simp
    · split
      · rename_i h
        exact vol473Marked φ z J e m (branch h) (y t) (vanish h t)
      · simp

end Q473Plus.Cad

