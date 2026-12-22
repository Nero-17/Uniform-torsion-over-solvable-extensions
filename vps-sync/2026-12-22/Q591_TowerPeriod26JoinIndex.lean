import Mathlib

namespace Q473Plus.Cad

/-- In the arithmetic cover the subgroup need not be normal. Surjectivity
modulo the geometric image gives the same sheets and the same index. -/
theorem period26_geometric_index
    {Δ Γ : Type} [Group Δ] [Group Γ] (ι : Δ →* Γ)
    (H J : Subgroup Γ) (hle : H ≤ J)
    (full : ∀ x : Γ, ∃ d : Δ, (ι d)⁻¹ * x ∈ H) :
    (J.comap ι).index = J.index := by
  let f : (Δ ⧸ J.comap ι) → Γ ⧸ J := Quotient.lift
    (fun d : Δ => (⟦ι d⟧ : Γ ⧸ J)) (by
      intro a b hab
      have h : ι (a⁻¹ * b) ∈ J := hab
      rw [map_mul, map_inv] at h
      exact Quotient.sound h)
  have hf : Function.Bijective f := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | _ a =>
        induction y using Quotient.inductionOn with
        | _ b =>
          intro e
          have h : (ι a)⁻¹ * ι b ∈ J := Quotient.exact e
          apply Quotient.sound
          change ι (a⁻¹ * b) ∈ J
          rw [map_mul, map_inv]
          exact h
    · intro y
      induction y using Quotient.inductionOn with
      | _ x =>
        obtain ⟨d, hd⟩ := full x
        exact ⟨⟦d⟧, Quotient.sound (hle hd)⟩
  exact Nat.card_congr (Equiv.ofBijective f hf)

end Q473Plus.Cad
