import Tate106P7

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Regular80F7

variable {K L Ω Γ Δ : Type} [Field K] [Infinite K] [Field L] [Algebra K L]
    [Field Ω] [Group Γ] [Fintype Γ] [MulSemiringAction Γ L]
    [FaithfulSMul Γ L] [SMulCommClass Γ K L] [Group Δ] [MulAction Δ Ω]
    (A : AbelianVariety K) {r : ℕ}
variable [Finite (AddAut (Fin r → ZMod 3))] [MulAction Γ ((Fin r → ZMod 3) ≃+ (division A.Points 3))] [MulAction Δ ((Fin r → ZMod 3) ≃+ (division A.Points 3))]
    (m : ((Fin r → ZMod 3) ≃+ (division A.Points 3))) (q : Δ →* Γ) (j : L →+* Ω)
    (acts : ∀ (σ : Δ) (n : ((Fin r → ZMod 3) ≃+ (division A.Points 3))), σ • n = q σ • n)
    (coeff : ∀ (σ : Δ) (a : L), j (q σ • a) = σ • j a)
    (commute : ∀ (σ : Γ) (n : ((Fin r → ZMod 3) ≃+ (division A.Points 3))) (g : AddAut (Fin r → ZMod 3)),
      σ • change84G5 A n g = change84G5 A (σ • n) g)

include acts coeff commute in
theorem diagonalLabel44 :
    ∃ w : AddAut (Fin r → ZMod 3) → Ω,
      (∀ g, (∀ i, w (g * i) = w i) → g = 1) ∧
      (∀ (σ : Δ) g, change84G5 A m g = σ • m → ∀ i, w (g * i) = σ • w i) ∧
      ∃ c : Δ →* AddAut (Fin r → ZMod 3),
        (∀ σ, change84G5 A m (c σ) = σ • m) ∧
        (∀ σ g, (∀ i, w (g * i) = σ • w i) ↔ g = c σ) ∧
        (∀ σ τ, c (σ * τ) = c σ * c τ) ∧
        (∀ σ, c σ = 1 ↔ σ • m = m) := by
  obtain ⟨w, free, twist⟩ := label106P7 A m q j acts coeff commute
  choose a ha using fun σ : Δ => (uniqueChange84G5 A m (σ • m)).exists
  have inj := (orbit84G5 A m).1
  let c : Δ →* AddAut (Fin r → ZMod 3) :=
    { toFun := a
      map_one' := by
        apply inj
        rw [ha, one_smul]
        exact AddEquiv.ext (fun _ => rfl)
      map_mul' := by
        intro σ τ
        apply inj
        rw [ha, mul_smul, ← ha τ, acts σ, commute, ← acts σ m, ← ha σ]
        exact AddEquiv.ext (fun _ => rfl) }
  have hc (σ : Δ) : change84G5 A m (c σ) = σ • m := ha σ
  refine ⟨w, free, twist, c, hc, ?_, map_mul c, ?_⟩
  · intro σ g
    constructor
    · intro h
      apply mul_inv_eq_one.mp
      apply free
      intro i
      rw [mul_assoc, h, ← twist σ (c σ) (hc σ), mul_inv_cancel_left]
    · rintro rfl
      exact twist σ _ (hc σ)
  · intro σ
    have one : change84G5 A m 1 = m := AddEquiv.ext (fun _ => rfl)
    exact ⟨fun eq => (hc σ).symm.trans ((congrArg (change84G5 A m) eq).trans one),
      fun eq => inj ((hc σ).trans (eq.trans one.symm))⟩

end Q473Plus.Effect.RankTables
