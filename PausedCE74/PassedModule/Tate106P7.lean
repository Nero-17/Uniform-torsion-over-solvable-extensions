import Tate98M7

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
theorem label106P7 :
    ∃ w : AddAut (Fin r → ZMod 3) → Ω,
      (∀ g, (∀ i, w (g * i) = w i) → g = 1) ∧
      (∀ (σ : Δ) g, change84G5 A m g = σ • m → ∀ i, w (g * i) = σ • w i) := by
  obtain ⟨v, hv, ho⟩ := framePoint98M7 (L := L) A m commute
  have free := (evalPoint84_mem L _ v).mp ho
  refine ⟨fun i => j (v i⁻¹), ?_, ?_⟩
  · intro g h
    apply free g
    funext x
    change v (x * g⁻¹) = v x
    have hx : v ((g * x⁻¹)⁻¹) = v ((x⁻¹)⁻¹) := j.injective (h x⁻¹)
    simpa only [mul_inv_rev, inv_inv] using hx
  · intro σ g h i
    rw [acts] at h
    change j (v ((g * i)⁻¹)) = σ • j (v i⁻¹)
    rw [mul_inv_rev, hv (q σ) g h i⁻¹, coeff]

include acts coeff commute in
theorem orbit106P7 :
    ∃ w : AddAut (Fin r → ZMod 3) → Ω, ∃ u : ((Fin r → ZMod 3) ≃+ (division A.Points 3)) ≃
        {y : AddAut (Fin r → ZMod 3) → Ω // ∃ g : AddAut (Fin r → ZMod 3), ∀ i, y i = w (g * i)},
      (u m).val = w ∧
      (∀ (σ : Δ) n i, (u (σ • n)).val i = σ • (u n).val i) ∧
      (∀ y z : {y : AddAut (Fin r → ZMod 3) → Ω // ∃ g : AddAut (Fin r → ZMod 3), ∀ i, y i = w (g * i)},
        ∀ g : AddAut (Fin r → ZMod 3), (∀ i, z.val i = y.val (g * i)) →
          u.symm z = change84G5 A (u.symm y) g) := by
  obtain ⟨w, free, twist⟩ := label106P7 A m q j acts coeff commute
  have cm : ∀ (σ : Δ) (n : ((Fin r → ZMod 3) ≃+ (division A.Points 3))) (g : AddAut (Fin r → ZMod 3)),
      σ • change84G5 A n g = change84G5 A (σ • n) g := by
    intro σ n g
    rw [acts, acts, commute]
  exact ⟨w, orbitFiber90H5 A cm m w free twist⟩

end Q473Plus.Effect.RankTables


