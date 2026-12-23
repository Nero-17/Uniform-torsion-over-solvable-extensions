import s03_645_actionfixed
import s03_645_linear6
import s03_645_semi4

namespace Q473.Faithful645
open ActionFixed645 LinearSix S03Semi4

variable {R E : Type*} [CommRing R] [Field E] [Algebra R E]

private theorem separate (ω : E) (h2 : 2 * ω ≠ 0) (a b : E × E)
    (h : a + b = 0) (k : ω • a + (-ω) • b = 0) : a = 0 ∧ b = 0 := by
  have hb : b = -a := by rw [← neg_eq_iff_add_eq_zero.mpr h]
  rw [hb, neg_smul, smul_neg, neg_neg, ← add_smul, ← two_mul] at k
  have ha := (smul_eq_zero.mp k).resolve_left h2
  exact ⟨ha, by rw [hb, ha, neg_zero]⟩

set_option maxHeartbeats 1000000 in
theorem faithful (p : R) (u ω : E) (N L : ℕ)
    (hi : Function.Injective (algebraMap R E))
    (σ : E ≃+* E) (hf : ∀ r : R, σ (algebraMap R E r) = algebraMap R E r)
    (hw : σ ω = -ω) (h2 : 2 * ω ≠ 0) (hp : algebraMap R E p ≠ 0) (hu : u ≠ 0)
    (v : Fin 6 → R) (w : Fin 4 → R)
    (zero : ∀ X : Fin 4 → R,
      linearSix p u ω N L v (encode ω X) + coeff σ ω p L w (encode ω X) = 0) :
    v = 0 ∧ w = 0 := by
  have split (x : E × E) (X Y : Fin 4 → R)
      (hx : encode ω X = x) (hy : encode ω Y = ω • x) :
      LinearSix.act p u ω N L v x = 0 ∧ coeff σ ω p L w x = 0 := by
    have a := zero X
    have b := zero Y
    rw [hx] at a
    rw [hy] at b
    change LinearSix.act p u ω N L v (ω • x) + coeff σ ω p L w (ω • x) = 0 at b
    rw [commutes, anti σ ω p L hw] at b
    exact separate ω h2 _ _ a b
  obtain ⟨a, c⟩ := split (1,0) ![1,0,0,0] ![0,0,1,0]
    (by simp [encode]) (by simp [encode])
  obtain ⟨b, d⟩ := split (0,1) ![0,1,0,0] ![0,0,0,1]
    (by simp [encode]) (by simp [encode])
  rw [(columns p u ω N L v).1] at a
  rw [(columns p u ω N L v).2] at b
  have rec0 (x y : R) (e : entry p u ω N L x y = 0) : x = 0 ∧ y = 0 := by
    apply LinearSix.recover p u ω N L hi σ hf hw h2 hp hu
    rw [e]
    simp [entry]
  obtain ⟨v0,v1⟩ := rec0 (v 0) (v 1) (congrArg Prod.fst a)
  obtain ⟨v2,v3⟩ := rec0 (v 2) (v 3) (congrArg Prod.fst b)
  obtain ⟨v4,v5⟩ := rec0 (v 4) (v 5) (congrArg Prod.snd a)
  have w3 : w 3 = 0 := by
    apply hi
    rw [map_zero]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero L hp) hp) h2)
    rw [← recover_d σ ω p L hf hw w, c]
    simp
  rw [on_first, w3] at c
  rw [on_second] at d
  have clear (x : R) (e : algebraMap R E p ^ L * algebraMap R E x = 0) : x = 0 := by
    apply hi
    rw [map_zero]
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero L hp)
  have w0 := clear (w 0) (by simpa using congrArg Prod.fst c)
  have w1 := clear (w 1) (congrArg Prod.fst d)
  have w2 := clear (w 2) (congrArg Prod.snd c)
  constructor
  · funext i
    fin_cases i <;> assumption
  · funext i
    fin_cases i <;> assumption

end Q473.Faithful645
