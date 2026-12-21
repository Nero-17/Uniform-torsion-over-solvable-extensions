import Tate94J9

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

def orbitMap94K9 {Γ G L : Type*} [Group Γ] [Group G] [MulAction Γ L] (σ : Γ) :
    Quotient (frameOrbit94J9 G L) → Quotient (frameOrbit94J9 G L) :=
  Quotient.map (fun w i => σ • w i) (by
    intro x y h
    obtain ⟨g, hg⟩ := h
    exact ⟨g, fun i => congrArg (fun z : L => σ • z) (hg i)⟩)

variable {K : Type} [Field K] (A : AbelianVariety K) {r : ℕ}
local notation "V" => (Fin r → ZMod 3)
local notation "Frame" => (V ≃+ ↥(division A.Points 3))

theorem fixedOrbit94K9 {Γ L : Type*} [Group Γ] [MulAction Γ Frame] [MulAction Γ L]
    (commute : ∀ (σ : Γ) (n : Frame) (g : AddAut V),
      σ • change84G5 A n g = change84G5 A (σ • n) g)
    (m : Frame) (w : AddAut V → L)
    (free : ∀ g, (∀ i, w (g * i) = w i) → g = 1)
    (twist : ∀ (σ : Γ) g, change84G5 A m g = σ • m → ∀ i, w (g * i) = σ • w i) :
    ∀ σ : Γ, orbitMap94K9 σ (Quotient.mk (frameOrbit94J9 (AddAut V) L) w) =
      Quotient.mk (frameOrbit94J9 (AddAut V) L) w := by
  obtain ⟨v, base, gal, same⟩ := rebase94J9 A commute m w free twist
  intro σ
  change Quotient.mk (frameOrbit94J9 (AddAut V) L) (fun i => σ • w i) = _
  have eq : (fun i => σ • w i) = v (σ • m) := by
    funext i
    rw [gal, base]
  rw [eq]
  exact (same (σ • m)).1

end Q473Plus.Effect.RankTables
