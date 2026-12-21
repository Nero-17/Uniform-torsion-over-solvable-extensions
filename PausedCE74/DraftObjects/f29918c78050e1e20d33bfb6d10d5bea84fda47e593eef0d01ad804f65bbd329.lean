import Tate84G5
import Tate80F9

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

def frameOrbit94J9 (G L : Type*) [Group G] : Setoid (G → L) where
  r x y := ∃ g : G, ∀ i, y i = x (g * i)
  iseqv := by
    constructor
    · intro x
      exact ⟨1, fun i => by rw [one_mul]⟩
    · rintro x y ⟨g, h⟩
      exact ⟨g⁻¹, fun i => by rw [h, mul_inv_cancel_left]⟩
    · rintro x y z ⟨g, h⟩ ⟨k, t⟩
      exact ⟨g * k, fun i => by rw [t, h, mul_assoc]⟩

variable {K : Type} [Field K] (A : AbelianVariety K) {r : ℕ}
local notation "V" => (Fin r → ZMod 3)
local notation "Frame" => (V ≃+ ↥(division A.Points 3))

theorem rebase94J9 {Γ L : Type*} [Group Γ] [MulAction Γ Frame] [MulAction Γ L]
    (commute : ∀ (σ : Γ) (n : Frame) (g : AddAut V),
      σ • change84G5 A n g = change84G5 A (σ • n) g)
    (m : Frame) (w : AddAut V → L)
    (free : ∀ g, (∀ i, w (g * i) = w i) → g = 1)
    (twist : ∀ (σ : Γ) g, change84G5 A m g = σ • m → ∀ i, w (g * i) = σ • w i) :
    ∃ v : Frame → AddAut V → L, v m = w ∧
      (∀ (σ : Γ) n i, v (σ • n) i = σ • v n i) ∧
      ∀ n : Frame,
        Quotient.mk (frameOrbit94J9 (AddAut V) L) (v n) =
          Quotient.mk (frameOrbit94J9 (AddAut V) L) w ∧
        (∀ (σ : Γ) g, change84G5 A n g = σ • n → ∀ i, v n (g * i) = σ • v n i) ∧
        (∀ g, (∀ i, v n (g * i) = v n i) → g = 1) ∧
        ∀ u : Frame → AddAut V → L, u n = v n →
          (∀ a g i, u (change84G5 A a g) i = u a (g * i)) → u = v := by
  obtain ⟨v, ⟨base, equiv, gal, faithful⟩, _⟩ :=
    Q473Plus.Cad.extendRightFrame80F9 (change84G5 A)
      (fun n => by apply AddEquiv.ext; intro a; rfl)
      (fun n g h => by apply AddEquiv.ext; intro a; rfl)
      commute m (uniqueChange84G5 A m) w free twist
  refine ⟨v, base, gal, ?_⟩
  intro n
  refine ⟨?_, ?_, faithful n, ?_⟩
  · symm
    apply Quotient.sound
    obtain ⟨g, hg⟩ := (uniqueChange84G5 A m n).exists
    exact ⟨g, fun i => by rw [← hg, equiv, base]⟩
  · intro σ g hg i
    rw [← equiv, hg, gal]
  · intro u hu eu
    funext a i
    obtain ⟨g, hg⟩ := (uniqueChange84G5 A n a).exists
    rw [← hg, eu, hu, equiv]

end Q473Plus.Effect.RankTables
