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

theorem fixedOrbit94K9 {Γ L : Type*} [Group Γ] [MulAction Γ ((Fin r → ZMod 3) ≃+ (division A.Points 3))] [MulAction Γ L]
    (commute : ∀ (σ : Γ) (n : ((Fin r → ZMod 3) ≃+ (division A.Points 3))) (g : AddAut (Fin r → ZMod 3)),
      σ • change84G5 A n g = change84G5 A (σ • n) g)
    (m : ((Fin r → ZMod 3) ≃+ (division A.Points 3))) (w : AddAut (Fin r → ZMod 3) → L)
    (free : ∀ g : AddAut (Fin r → ZMod 3), (∀ i, w (g * i) = w i) → g = 1)
    (twist : ∀ (σ : Γ) g, change84G5 A m g = σ • m → ∀ i, w (g * i) = σ • w i) :
    ∀ σ : Γ, orbitMap94K9 σ (Quotient.mk (frameOrbit94J9 (AddAut (Fin r → ZMod 3)) L) w) =
      Quotient.mk (frameOrbit94J9 (AddAut (Fin r → ZMod 3)) L) w := by
  obtain ⟨v, base, gal, same⟩ := rebase94J9 A commute m w free twist
  intro σ
  change Quotient.mk (frameOrbit94J9 (AddAut (Fin r → ZMod 3)) L) (fun i => σ • w i) = _
  have eq : (fun i => σ • w i) = v (σ • m) := by
    funext i
    rw [gal, base]
  rw [eq]
  exact (same (σ • m)).1

end Q473Plus.Effect.RankTables

