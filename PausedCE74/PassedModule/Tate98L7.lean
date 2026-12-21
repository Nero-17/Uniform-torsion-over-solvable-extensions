import Tate94J7
import Tate90H5

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Regular80F7
open scoped TensorProduct

variable {K L Γ : Type} [Field K] [Infinite K] [Field L] [Algebra K L]
    [Group Γ] [DistribMulAction Γ L] [SMulCommClass Γ K L]
    (A : AbelianVariety K) {r : ℕ}
variable [MulAction Γ ((Fin r → ZMod 3) ≃+ (division A.Points 3))] (m : ((Fin r → ZMod 3) ≃+ (division A.Points 3)))

noncomputable def twist98L7 (Γ L : Type) [Group Γ] [Field L] [Algebra K L]
    [DistribMulAction Γ L] [SMulCommClass Γ K L] [MulAction Γ ((Fin r → ZMod 3) ≃+ (division A.Points 3))] :
    Submodule K (AddAut (Fin r → ZMod 3) → L) where
  carrier := {v | ∀ (σ : Γ) (g : AddAut (Fin r → ZMod 3)), change84G5 A m g = σ • m →
    ∀ x, v (x * g⁻¹) = σ • v x}
  zero_mem' := by intro σ g h x; exact (smul_zero σ).symm
  add_mem' := by
    intro v w hv hw σ g h x
    change v (x * g⁻¹) + w (x * g⁻¹) = σ • (v x + w x)
    rw [hv σ g h x, hw σ g h x, smul_add]
  smul_mem' := by
    intro c v hv σ g h x
    change c • v (x * g⁻¹) = σ • (c • v x)
    rw [hv σ g h x, smul_comm σ c]

theorem orbit98L7 [Finite (AddAut (Fin r → ZMod 3))]
    (commute : ∀ (σ : Γ) (n : ((Fin r → ZMod 3) ≃+ (division A.Points 3))) (g : AddAut (Fin r → ZMod 3)),
      σ • change84G5 A n g = change84G5 A (σ • n) g)
    (e : (L ⊗[K] ↥(twist98L7 A m Γ L)) ≃ₗ[L] (AddAut (Fin r → ZMod 3) → L))
    (pure : ∀ (c : L) (v : ↥(twist98L7 A m Γ L)), e (c ⊗ₜ[K] v) = c • v.val) :
    ∃ w : AddAut (Fin r → ZMod 3) → L, ∃ u : ((Fin r → ZMod 3) ≃+ (division A.Points 3)) ≃
        {y : AddAut (Fin r → ZMod 3) → L // ∃ g : AddAut (Fin r → ZMod 3), ∀ i, y i = w (g * i)},
      (u m).val = w ∧
      (∀ (σ : Γ) n i, (u (σ • n)).val i = σ • (u n).val i) ∧
      (∀ y z : {y : AddAut (Fin r → ZMod 3) → L // ∃ g : AddAut (Fin r → ZMod 3), ∀ i, y i = w (g * i)},
        ∀ g : AddAut (Fin r → ZMod 3), (∀ i, z.val i = y.val (g * i)) →
          u.symm z = change84G5 A (u.symm y) g) := by
  obtain ⟨v, _, free⟩ := twistedPoint94J7 (twist98L7 A m Γ L) e pure
  refine ⟨fun i => v.val i⁻¹, orbitFiber90H5 A commute m (fun i => v.val i⁻¹) ?_ ?_⟩
  · intro g h
    apply free g
    funext x
    change v.val (x * g⁻¹) = v.val x
    simpa only [mul_inv_rev, inv_inv] using h x⁻¹
  · intro σ g h i
    change v.val ((g * i)⁻¹) = σ • v.val i⁻¹
    rw [mul_inv_rev]
    exact v.property σ g h i⁻¹

end Q473Plus.Effect.RankTables

