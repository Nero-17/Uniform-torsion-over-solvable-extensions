import Mathlib

namespace Q473Plus.S08

theorem conditional2128 {U V W : Type*} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] (R : U → V) (P : V → U) (D : U → V)
    (E : V → W) (Q : W →+ V) (B : U → V)
    (F : ℤ → U → Prop) (G : ℤ → V → Prop)
    (u : U) (r s : ℤ) (hs : 1 ≤ s) (hr : 10 * s ≤ r)
    (res : G r (R u)) (bianchi : E (R u) = 0)
    (expand : ∀ x, R (u - x) = R u - D x + B x)
    (pBound : ∀ n y, G n y → F (n - s) (P y))
    (hom : ∀ n y, G n y → G (n + 4 * s) (D (P y) + Q (E y) - y))
    (quad : ∀ n x, F n x → G (2 * n) (B x))
    (mono : ∀ m n y, m ≤ n → G n y → G m y)
    (neg : ∀ n y, G n y → G n (-y))
    (add : ∀ n y z, G n y → G n z → G n (y + z)) :
    F (r - s) (P (R u)) ∧ G (2 * r - 2 * s) (B (P (R u))) ∧
      G (r + 4 * s) (R (u - P (R u))) := by
  have hp := pBound r (R u) res
  have hb := quad (r - s) _ hp
  rw [mul_sub] at hb
  have he := neg _ _ (hom r (R u) res)
  rw [bianchi, map_zero, add_zero, neg_sub] at he
  refine ⟨hp, hb, ?_⟩
  rw [expand]
  exact add _ _ _ he (mono _ (2 * r - 2 * s) _ (by omega) hb)

end Q473Plus.S08
