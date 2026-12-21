import Tate98L9
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
variable {K : Type} [Field K] (A : AbelianVariety K) {r : ℕ}
local notation "V" => (Fin r → ZMod 3)
local notation "Frame" => (V ≃+ ↥(division A.Points 3))

theorem rationalFrame102N9 {Γ L R : Type*} [Group Γ] [Field L] [Algebra K L] [CommRing R] [Algebra K R] [MulAction Γ Frame] [MulAction Γ L]
    (commute : ∀ (σ : Γ) (n : Frame) (g : AddAut V),
      σ • change84G5 A n g = change84G5 A (σ • n) g)
    (m : Frame) (w : AddAut V → L)
    (free : ∀ g, (∀ i, w (g * i) = w i) → g = 1)
    (twist : ∀ (σ : Γ) g, change84G5 A m g = σ • m → ∀ i, w (g * i) = σ • w i) 
    (π : {w : AddAut V → L // ∀ g, (∀ i, w (g * i) = w i) → g = 1} → (R →ₐ[K] L))
    (orbit : ∀ x y : {w : AddAut V → L // ∀ g, (∀ i, w (g * i) = w i) → g = 1}, (∃ g : AddAut V, ∀ i, y.val i = x.val (g * i)) → π x = π y)
    (gal : ∀ (σ : Γ) (x y : {w : AddAut V → L // ∀ g, (∀ i, w (g * i) = w i) → g = 1}), (∀ i, y.val i = σ • x.val i) →
      ∀ a, π y a = σ • π x a) 
    (realize : ∀ σ : L ≃ₐ[K] L, ∃ γ : Γ, ∀ x : L, γ • x = σ x)
    (constants : ∀ x : L, (∀ σ : L ≃ₐ[K] L, σ x = x) → ∃ c : K, algebraMap K L c = x) :
    ∃! p : R →ₐ[K] K, ∀ a, algebraMap K L (p a) = π ⟨w, free⟩ a := by
  let z : {z // freeOrbit98L9 (AddAut V) L z} :=
    ⟨Quotient.mk (frameOrbit94J9 (AddAut V) L) w, w, rfl, free⟩
  obtain ⟨f, rep, equiv⟩ := project98L9 π orbit gal
  have h := fixedToRational98L9 z (fixedOrbit94K9 A commute m w free twist)
    f (fun σ t => equiv σ z t) realize constants
  rw [rep z ⟨w, free⟩ rfl] at h
  exact h

end Q473Plus.Effect.RankTables
