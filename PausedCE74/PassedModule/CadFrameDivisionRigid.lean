import IRigidTate

namespace Q473Plus.Cad
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety

theorem fixed_frame_division_three2970
    {W : Type} [AddCommGroup W] {g : ℕ}
    (e : (Fin (2*g) → ZMod 3) ≃+ ↥(division W 3))
    (a : W ≃+ W) :
    (∀ i, a (e i).val = (e i).val) ↔
      rigidDivision473 a 3 = AddEquiv.refl ↥(division W 3) := by
  constructor
  · intro h
    apply AddEquiv.ext
    intro x
    obtain ⟨i, rfl⟩ := e.surjective x
    exact Subtype.ext (h i)
  · intro h i
    exact congrArg Subtype.val (DFunLike.congr_fun h (e i))

theorem all_frames_division_three2970
    {W : Type} [AddCommGroup W] {g : ℕ}
    (e : (Fin (2*g) → ZMod 3) ≃+ ↥(division W 3))
    (a : W ≃+ W)
    (h : ∀ f : (Fin (2*g) → ZMod 3) ≃+ ↥(division W 3),
      ∀ i, a (f i).val = (f i).val) :
    ∀ x : ↥(division W 3), a x.val = x.val := by
  have fixed := (fixed_frame_division_three2970 e a).mp (h e)
  intro x
  exact congrArg Subtype.val (DFunLike.congr_fun fixed x)

end Q473Plus.Cad
