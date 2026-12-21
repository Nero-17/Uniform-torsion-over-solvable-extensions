import Tate106P7

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Regular80F7

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (L : IntermediateField K Ω)
    (stable : ∀ (σ : Ω ≃ₐ[K] Ω) (x : Ω), x ∈ L → σ x ∈ L)

noncomputable def restrictNative7 :
    (Ω ≃ₐ[K] Ω) →* (L ≃ₐ[K] L) where
  toFun σ :=
    { toFun := fun x => ⟨σ x.val, stable σ _ x.property⟩
      invFun := fun x => ⟨σ.symm x.val, stable σ.symm _ x.property⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.val)
      map_mul' := fun x y => Subtype.ext (map_mul σ x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add σ x.val y.val)
      commutes' := fun k => Subtype.ext (σ.commutes k) }
  map_one' := by apply AlgEquiv.ext; intro x; rfl
  map_mul' := by intro σ τ; apply AlgEquiv.ext; intro x; rfl

theorem restrictNative7_apply (σ : Ω ≃ₐ[K] Ω) (a : L) :
    algebraMap L Ω (restrictNative7 L stable σ a) = σ (algebraMap L Ω a) := rfl

theorem mem_ker_restrictNative7_iff (σ : Ω ≃ₐ[K] Ω) :
    σ ∈ (restrictNative7 L stable).ker ↔ ∀ x : Ω, x ∈ L → σ x = x := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h x hx
    have e := restrictNative7_apply L stable σ (⟨x, hx⟩ : L)
    rw [h] at e
    exact e.symm
  · intro h
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    exact h x.val x.property

variable [Infinite K] [FiniteDimensional K L] (A : AbelianVariety K) {r : ℕ}
local notation "V" => (Fin r → ZMod 3)
local notation "Frame" => (V ≃+ (division A.Points 3))

theorem labelNative7 [Finite (AddAut V)]
    [MulAction (L ≃ₐ[K] L) Frame] [MulAction (Ω ≃ₐ[K] Ω) Frame]
    (m : Frame)
    (atFrame : ∀ σ : Ω ≃ₐ[K] Ω, σ • m = restrictNative7 L stable σ • m)
    (baseChange : ∀ (σ : Ω ≃ₐ[K] Ω) (n : Frame) (g : AddAut V),
      σ • change84G5 A n g = change84G5 A (σ • n) g)
    (finiteChange : ∀ (σ : L ≃ₐ[K] L) (n : Frame) (g : AddAut V),
      σ • change84G5 A n g = change84G5 A (σ • n) g) :
    ∃ w : AddAut V → Ω,
      (∀ g, (∀ i, w (g * i) = w i) → g = 1) ∧
      (∀ (σ : Ω ≃ₐ[K] Ω) g, change84G5 A m g = σ • m → ∀ i, w (g * i) = σ • w i) := by
  classical
  letI := Fintype.ofFinite (L ≃ₐ[K] L)
  refine label106P7 A m (restrictNative7 L stable) (algebraMap L Ω) ?_ ?_ finiteChange
  · intro σ n
    obtain ⟨g, rfl⟩ := (orbit84G5 A m).surjective n
    rw [baseChange, finiteChange, atFrame]
  · intro σ a
    exact restrictNative7_apply L stable σ a

end Q473Plus.Effect.RankTables

