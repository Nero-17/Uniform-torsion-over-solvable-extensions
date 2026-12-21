import Mathlib

namespace Q473Plus.Cad

theorem extendRightFrame80F9 {M G Γ L : Type*} [Group G] [Group Γ]
    [MulAction Γ M] [MulAction Γ L]
    (act : M → G → M) (unit : ∀ n, act n 1 = n)
    (mul : ∀ n g h, act (act n g) h = act n (g * h))
    (commute : ∀ (σ : Γ) n g, σ • act n g = act (σ • n) g)
    (m : M) (torsor : ∀ n, ∃! g, act m g = n)
    (w : G → L) (free : ∀ g, (∀ i, w (g * i) = w i) → g = 1)
    (twist : ∀ (σ : Γ) g, act m g = σ • m → ∀ i, w (g * i) = σ • w i) :
    ∃! v : M → G → L, v m = w ∧
      (∀ n g i, v (act n g) i = v n (g * i)) ∧
      (∀ (σ : Γ) n i, v (σ • n) i = σ • v n i) ∧
      (∀ n g, (∀ i, v n (g * i) = v n i) → g = 1) := by
  classical
  choose c hc using fun n => (torsor n).exists
  let v : M → G → L := fun n i => w (c n * i)
  have atMark (g i : G) : v (act m g) i = w (g * i) := by
    have eq := (torsor (act m g)).unique (hc (act m g)) rfl
    exact congrArg (fun a => w (a * i)) eq
  have base : v m = w := by
    funext i
    simpa only [unit, one_mul] using atMark 1 i
  have equiv (n : M) (g i : G) : v (act n g) i = v n (g * i) := by
    rw [← hc n, mul, atMark, atMark, mul_assoc]
  refine ⟨v, ⟨base, equiv, ?_, ?_⟩, ?_⟩
  · intro σ n i
    rw [← hc n, commute, equiv, atMark]
    exact twist σ (c (σ • m)) (hc _) (c n * i)
  · intro n g h
    apply mul_left_cancel (a := c n)
    rw [mul_one]
    have ht : c n * g * (c n)⁻¹ = 1 := by
      apply free
      intro i
      have hi := h ((c n)⁻¹ * i)
      change w (c n * (g * ((c n)⁻¹ * i))) = w (c n * ((c n)⁻¹ * i)) at hi
      simpa only [mul_assoc, mul_inv_cancel_left] using hi
    exact (mul_inv_eq_one.mp ht)
  · rintro u ⟨hu, eu, _, _⟩
    funext n i
    rw [← hc n, eu, hu, atMark]

end Q473Plus.Cad
