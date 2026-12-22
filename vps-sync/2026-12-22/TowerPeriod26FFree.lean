import TowerPeriod26FPoint

namespace Q473Plus.Cad

/-- The free frame determines the unique change of marking on the
diagonal orbit. With left actions the resulting map reverses products. -/
theorem freeFrameOrbitDescent
    {Γ G M L : Type*} [Group Γ] [Group G] [MulAction Γ L]
    [MulAction G M] [MulAction Γ M]
    (m : M) (w : G → L)
    (regular : ∀ g : G, (∀ i, w (i * g) = w i) → g = 1)
    (lift : ∀ σ : Γ, ∃! g : G, g • m = σ • m ∧
      ∀ i : G, w (i * g) = σ • w i) :
    ∃! c : Γ → G, (∀ σ : Γ, c σ • m = σ • m) ∧
      (∀ (σ : Γ) (i : G), w (i * c σ) = σ • w i) ∧
      c 1 = 1 ∧ (∀ σ τ : Γ, c (σ * τ) = c τ * c σ) := by
  have unique : ∀ g h : G, (∀ i : G, w (i * g) = w (i * h)) → g = h := by
    intro g h eq
    apply inv_mul_eq_one.mp
    apply regular
    intro i
    rw [← mul_assoc, ← eq (i * g⁻¹), inv_mul_cancel_right]
  choose c hc using fun σ => (lift σ).exists
  refine ⟨c, ⟨fun σ => (hc σ).1, fun σ => (hc σ).2, ?_, ?_⟩, ?_⟩
  · apply regular
    intro i
    rw [(hc 1).2, one_smul]
  · intro σ τ
    apply unique
    intro i
    rw [(hc (σ * τ)).2, ← mul_assoc, (hc σ).2, (hc τ).2, mul_smul]
  · intro d hd
    funext σ
    exact unique _ _ fun i => (hd.2.1 σ i).trans ((hc σ).2 i).symm

end Q473Plus.Cad
