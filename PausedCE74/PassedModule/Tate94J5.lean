import Tate90H5

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

variable {K : Type} [Field K] (A : AbelianVariety K) {r : ℕ}
local notation "V" => (Fin r → ZMod 3)
local notation "Frame" => (V ≃+ (division A.Points 3))

theorem inverseGal94J5 {Γ L : Type*} [Group Γ] [MulAction Γ Frame] [MulAction Γ L]
    (commute : ∀ (σ : Γ) (n : Frame) (g : AddAut V), σ • change84G5 A n g = change84G5 A (σ • n) g)
    (m : Frame) (w : AddAut V → L)
    (free : ∀ g, (∀ i, w (g * i) = w i) → g = 1)
    (twist : ∀ (σ : Γ) g, change84G5 A m g = σ • m → ∀ i, w (g * i) = σ • w i) :
    ∃ u : Frame ≃ {y : AddAut V → L // ∃ g : AddAut V, ∀ i, y i = w (g * i)},
      (u m).val = w ∧
      (∀ (σ : Γ) n i, (u (σ • n)).val i = σ • (u n).val i) ∧
      (∀ y z : {y : AddAut V → L // ∃ g : AddAut V, ∀ i, y i = w (g * i)}, ∀ g : AddAut V, (∀ i, z.val i = y.val (g * i)) →
        u.symm z = change84G5 A (u.symm y) g) ∧
      (∀ (σ : Γ) (y z : {y : AddAut V → L // ∃ g : AddAut V, ∀ i, y i = w (g * i)}),
        (∀ i, z.val i = σ • y.val i) → u.symm z = σ • u.symm y) ∧
      (∀ (σ : Γ) (n : Frame), σ • n = n ↔ ∀ i, σ • (u n).val i = (u n).val i) := by
  obtain ⟨u, base, gal, inv⟩ := orbitFiber90H5 A commute m w free twist
  refine ⟨u, base, gal, inv, ?_, ?_⟩
  · intro σ y z hz
    apply u.injective
    rw [u.apply_symm_apply]
    apply Subtype.ext
    funext i
    rw [gal, u.apply_symm_apply, hz]
  · intro σ n
    constructor
    · intro hn i
      rw [← gal, hn]
    · intro h
      apply u.injective
      apply Subtype.ext
      funext i
      exact (gal σ n i).trans (h i)

end Q473Plus.Effect.RankTables

