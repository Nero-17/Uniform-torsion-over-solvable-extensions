import Tate98M7

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Regular80F7

variable {K L Ω Γ Δ : Type} [Field K] [Infinite K] [Field L] [Algebra K L]
    [Field Ω] [Group Γ] [Fintype Γ] [MulSemiringAction Γ L]
    [FaithfulSMul Γ L] [SMulCommClass Γ K L] [Group Δ] [MulAction Δ Ω]
    (A : AbelianVariety K) {r : ℕ}
local notation "V" => (Fin r → ZMod 3)
local notation "Frame" => (V ≃+ (division A.Points 3))
variable [Finite (AddAut V)] [MulAction Γ Frame] [MulAction Δ Frame]
    (m : Frame) (q : Δ →* Γ) (j : L →+* Ω)
    (acts : ∀ (σ : Δ) (n : Frame), σ • n = q σ • n)
    (coeff : ∀ (σ : Δ) (a : L), j (q σ • a) = σ • j a)
    (commute : ∀ (σ : Γ) (n : Frame) (g : AddAut V),
      σ • change84G5 A n g = change84G5 A (σ • n) g)

include acts coeff commute in
theorem label106P7 :
    ∃ w : AddAut V → Ω,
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
    ∃ w : AddAut V → Ω, ∃ u : Frame ≃
        {y : AddAut V → Ω // ∃ g : AddAut V, ∀ i, y i = w (g * i)},
      (u m).val = w ∧
      (∀ (σ : Δ) n i, (u (σ • n)).val i = σ • (u n).val i) ∧
      (∀ y z : {y : AddAut V → Ω // ∃ g : AddAut V, ∀ i, y i = w (g * i)},
        ∀ g : AddAut V, (∀ i, z.val i = y.val (g * i)) →
          u.symm z = change84G5 A (u.symm y) g) := by
  obtain ⟨w, free, twist⟩ := label106P7 A m q j acts coeff commute
  have cm : ∀ (σ : Δ) (n : Frame) (g : AddAut V),
      σ • change84G5 A n g = change84G5 A (σ • n) g := by
    intro σ n g
    rw [acts, acts, commute]
  exact ⟨w, orbitFiber90H5 A cm m w free twist⟩

end Q473Plus.Effect.RankTables

