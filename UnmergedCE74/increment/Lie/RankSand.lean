import RankActual
import RankMin
import Q473Plus.Lie.Sandwich

namespace Q473Plus.Lie.Nearby
open Matrix

theorem rank_sand_actual {R V : Type} [CommRing R] [CommRing V]
    [IsDomain V] [ValuationRing V] {r d : ℕ} [NeZero r]
    (total : ∀ x y : V, x ∣ y ∨ y ∣ x)
    (j : R →+* V) (β : Fin r → V) (p δ : V)
    (hp : p ≠ 0) (hnu : ¬ IsUnit p) (a b n : ℕ) (hn : a + b < n)
    (hδ : δ^2 ∣ p^a) (w : Fin d → V) (i : Fin d) (hi : IsUnit (w i))
    (f : Fin r → Fin r → Matrix (Fin d) (Fin d) R)
    (upper : ∀ x, along j β (p^n) w (act f x))
    (lower : ∃ x, p^n ∣ flat j β (act f x) i - p^b * w i)
    (P Q : Matrix (Fin d) (Fin d) V) (inv : Q * P = δ • (1 : Matrix (Fin d) (Fin d) V))
    (rep : ∀ l, Repeated (P * columnBlock j β f l * Q)) : False := by
  obtain ⟨x,err,he⟩ := lower
  rw [flat_act] at he
  obtain ⟨l,k,m,t,Y,ht,hd,pivot,eq⟩ :=
    rank_minimum_actual total p hp hnu n b (by omega) (columnBlock j β f)
      i (fun l s => j (x l s)) (w i) hi err (by
        rw [add_comm]
        exact sub_eq_iff_eq_add.mp he)
  obtain ⟨c,hc⟩ := along_columns j β (p^n) w f upper l
  obtain ⟨u,hu⟩ := normalized_block_along_actual p t n b (by omega) ht hd w c i hi Y
    (by intro s z; rw [eq]; exact hc s z)
  have hy : Y k m = 1 := mul_left_cancel₀ ht (pivot.trans (mul_one t).symm)
  have hrep : Repeated (P * Y * Q) := by
    have scale : columnBlock j β f l = t • Y := by
      ext s z
      exact (eq s z).symm
    have h := rep l
    rw [scale, mul_smul_comm, smul_mul_assoc] at h
    simp only [Repeated, Matrix.smul_apply, smul_eq_mul] at h
    intro s z
    rcases h s z with zero | ⟨v,q,e,e₁,e₂⟩
    · exact Or.inl ((mul_eq_zero.mp zero).resolve_left ht)
    · exact Or.inr ⟨v,q,mul_left_cancel₀ ht e,
        (mul_eq_zero.mp e₁).resolve_left ht,(mul_eq_zero.mp e₂).resolve_left ht⟩
  have hdiv := repeated_transfer (p^(n-b)) δ P Q Y inv hrep w u hu k m
  rw [hy, mul_one] at hdiv
  exact depth_contradiction p δ 1 a 0 (n-b) (by omega) hp hnu hδ
    (by simpa using hdiv) (by simp)

end Q473Plus.Lie.Nearby
