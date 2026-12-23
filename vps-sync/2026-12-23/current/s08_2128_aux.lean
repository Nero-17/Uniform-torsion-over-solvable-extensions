import Mathlib

namespace Q473.Homotopy2128

/-- Congruences of order k are written C k. R and H bound the residual
and the homotopy defect respectively. F is the fixed-P Newton update. -/
theorem iterate_limit {X : Type*} (s : ℕ) (hs : 0 < s)
    (C : ℕ → X → X → Prop) (R H : ℕ → X → Prop)
    (bounded lambdaUpper exactMap : X → Prop) (F : X → X) (a : X)
    (refl : ∀ k x, C k x x)
    (trans : ∀ k x y z, C k x y → C k y z → C k x z)
    (weak : ∀ k j x y, k ≤ j → C j x y → C k x y)
    (complete : ∀ u : ℕ → X, (∀ k m n, k ≤ m → m ≤ n → C k (u m) (u n)) →
      ∃ b, ∀ k, ∃ N, ∀ n, N ≤ n → C k (u n) b)
    (initR : R (10*s) a) (initH : H (4*s) a)
    (initB : bounded a) (initL : lambdaUpper a)
    (corr : ∀ r x, 10*s ≤ r → R r x → C (r-s) x (F x))
    (linear : ∀ k x y, C (k+s) x y → H k x → H k y)
    (expand : ∀ r x, 10*s ≤ r → H (4*s) x → R r x →
      R (min (r+4*s) (2*r-2*s)) (F x))
    (down : ∀ k j x, k ≤ j → R j x → R k x)
    (stableB : ∀ x y, C (9*s) x y → bounded x → bounded y)
    (stableL : ∀ x y, C (9*s) x y → lambdaUpper x → lambdaUpper y)
    (cont : ∀ k x y, C (k+s) x y → R (k+s) x → R k y)
    (sep : ∀ y, (∀ k, R k y) → exactMap y) :
    ∃ u : ℕ → X, ∃ b, u 0 = a ∧ (∀ n, u (n+1) = F (u n)) ∧
      (∀ n, H (4*s) (u n) ∧ R (10*s+n) (u n)) ∧
      (∀ k, ∃ N, ∀ n, N ≤ n → C k (u n) b) ∧
      exactMap b ∧ bounded b ∧ lambdaUpper b := by
  let u : ℕ → X := Nat.rec a (fun _ x => F x)
  have inv (n : ℕ) : H (4*s) (u n) ∧ R (10*s+n) (u n) := by
    induction n with
    | zero => exact ⟨initH, initR⟩
    | succ n ih =>
      have hc := corr (10*s+n) (u n) (by omega) ih.2
      have hr := expand (10*s+n) (u n) (by omega) ih.1 ih.2
      change H (4*s) (F (u n)) ∧ R (10*s+n.succ) (F (u n))
      exact ⟨linear _ _ _ (weak (4*s+s) (10*s+n-s) _ _ (by omega) hc) ih.1,
        down _ _ _ (by omega) hr⟩
  have tailC (k m n : ℕ) (hk : k ≤ 9*s+m) (hm : m ≤ n) : C k (u m) (u n) := by
    induction n, hm using Nat.le_induction with
    | base => exact refl _ _
    | succ n hn ih =>
      have hc := corr (10*s+n) (u n) (by omega) (inv n).2
      exact trans _ _ _ (F (u n)) ih (weak k (10*s+n-s) _ _ (by omega) hc)
  obtain ⟨b, hb⟩ := complete u (fun k m n h h' => tailC k m n (by omega) h')
  obtain ⟨N, hN⟩ := hb (9*s)
  have hab : C (9*s) a b :=
    trans _ (u 0) _ _ (tailC (9*s) 0 N (by omega) (Nat.zero_le N)) (hN N le_rfl)
  refine ⟨u, b, rfl, fun _ => rfl, inv, hb, sep b ?_, stableB _ _ hab initB,
    stableL _ _ hab initL⟩
  intro k
  obtain ⟨M, hM⟩ := hb (k+s)
  exact cont k _ _ (hM (M+k+s) (by omega))
    (down _ _ _ (by omega) (inv (M+k+s)).2)

end Q473.Homotopy2128
