import Q473Plus.OrbitExtension
namespace Q473Plus
theorem transport_extension {G Γ Z X B : Type} [Group G] [Group Γ]
    [MulAction G X] [MulAction Γ X] [MulAction Γ Z]
    (shift : G → B) (conjugate : Γ → B) (f : Z → X)
    (inj : Function.Injective shift)
    (same : ∀ s t, conjugate s = conjugate t → shift 1 = conjugate (t⁻¹ * s))
    (compat : ∀ g s, shift g = conjugate s → ∀ z, g⁻¹ • f (s • z) = s • f z) :
    ∃ F : B → Z → X, (∀ z, F (shift 1) z = f z) ∧
      (∀ g z, F (shift g) z = g⁻¹ • f z) ∧
      ∀ s z, F (conjugate s) (s • z) = s • f z := by
  let a : G → Z → X := fun g z => g⁻¹ • f z
  let b : Γ → Z → X := fun s z => s • f (s⁻¹ • z)
  have eq (s t : Γ) (e : conjugate s = conjugate t) : b s = b t := by
    funext z
    have h := compat 1 _ (same s t e) (s⁻¹ • z)
    simp only [inv_one,one_smul,mul_smul,smul_inv_smul] at h
    unfold b
    rw [h,smul_inv_smul]
  have both (g : G) (s : Γ) (e : shift g = conjugate s) : a g = b s := by
    funext z
    simpa only [smul_inv_smul] using compat g s e (s⁻¹ • z)
  obtain ⟨F,shifted,conj⟩ := orbit_extension shift conjugate a b inj eq both
  refine ⟨F,fun z => ?_,fun g z => congrFun (shifted g) z,fun s z => ?_⟩
  · simp [shifted,a]
  · simp [conj,b]
end Q473Plus
