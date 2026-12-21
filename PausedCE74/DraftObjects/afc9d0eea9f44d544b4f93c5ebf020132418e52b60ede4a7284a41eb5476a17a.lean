import Tate84G5
import Tate80F9

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

variable {K : Type} [Field K] (A : AbelianVariety K) {r : ℕ}
local notation "V" => (Fin r → ZMod 3)
local notation "Frame" => (V ≃+ (division A.Points 3))

theorem orbitFiber90H5 {Γ L : Type*} [Group Γ] [MulAction Γ Frame] [MulAction Γ L]
    (commute : ∀ (σ : Γ) (n : Frame) (g : AddAut V), σ • change84G5 A n g = change84G5 A (σ • n) g)
    (m : Frame) (w : AddAut V → L)
    (free : ∀ g, (∀ i, w (g * i) = w i) → g = 1)
    (twist : ∀ (σ : Γ) g, change84G5 A m g = σ • m → ∀ i, w (g * i) = σ • w i) :
    ∃ u : Frame ≃ {y : AddAut V → L // ∃ g : AddAut V, ∀ i, y i = w (g * i)},
      (u m).val = w ∧
      (∀ (σ : Γ) n i, (u (σ • n)).val i = σ • (u n).val i) ∧
      (∀ y z : {y : AddAut V → L // ∃ g : AddAut V, ∀ i, y i = w (g * i)}, ∀ g : AddAut V, (∀ i, z.val i = y.val (g * i)) →
        u.symm z = change84G5 A (u.symm y) g) := by
  obtain ⟨v, ⟨base, equiv, gal, faithful⟩, _⟩ :=
    Q473Plus.Cad.extendRightFrame80F9 (change84G5 A)
      (fun n => by apply AddEquiv.ext; intro a; rfl)
      (fun n g h => by apply AddEquiv.ext; intro a; rfl)
      commute m (uniqueChange84G5 A m) w free twist
  have orbit (n : Frame) : ∃ g : AddAut V, ∀ i, v n i = w (g * i) := by
    obtain ⟨g, rfl⟩ := (uniqueChange84G5 A m n).exists
    refine ⟨g, ?_⟩
    intro i
    rw [equiv, base]
  let f := fun n : Frame =>
    (⟨v n, orbit n⟩ : {y : AddAut V → L // ∃ g : AddAut V, ∀ i, y i = w (g * i)})
  have inj : Function.Injective f := by
    intro a b hab
    obtain ⟨g, hg⟩ := (uniqueChange84G5 A a b).exists
    have one : g = 1 := by
      apply faithful a g
      intro i
      rw [← equiv, hg]
      exact congrArg (fun y : AddAut V → L => y i) (show v b = v a from congrArg Subtype.val hab.symm)
    rw [← hg, one]
    apply AddEquiv.ext
    intro i
    rfl
  have surj : Function.Surjective f := by
    rintro ⟨y, g, hg⟩
    refine ⟨change84G5 A m g, Subtype.ext ?_⟩
    change v (change84G5 A m g) = y
    funext i
    rw [equiv, base, hg]
  let u := Equiv.ofBijective f ⟨inj, surj⟩
  refine ⟨u, base, gal, ?_⟩
  intro y z g h
  apply u.injective
  rw [u.apply_symm_apply]
  apply Subtype.ext
  funext i
  change z.val i = v (change84G5 A (u.symm y) g) i
  rw [equiv, h]
  exact congrArg (fun a : {y : AddAut V → L // ∃ g : AddAut V, ∀ i, y i = w (g * i)} => a.val (g * i)) (u.apply_symm_apply y).symm

end Q473Plus.Effect.RankTables

