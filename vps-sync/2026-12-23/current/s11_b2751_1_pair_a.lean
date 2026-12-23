import Mathlib

namespace Q473Plus.Isotopy2751

variable {X B F : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace F]

/-- Restrict a chart of pairs to its open stratum. -/
def openChart (D : Set X) (E : Set F) (e : X ≃ₜ B × F)
    (pair : ∀ x, x ∈ D ↔ (e x).2 ∈ E) :
    ↥(Dᶜ : Set X) ≃ₜ B × ↥(Eᶜ : Set F) where
  toFun x := ((e x.val).1, ⟨(e x.val).2, fun h => x.property ((pair _).mpr h)⟩)
  invFun y := ⟨e.symm (y.1, y.2.val), by
    intro h
    have hm := (pair _).mp h
    rw [e.apply_symm_apply] at hm
    exact y.2.property hm⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := by
    apply Prod.ext
    · have hfst := congrArg Prod.fst (e.apply_symm_apply (y.1, y.2.val))
      exact hfst
    · exact Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (y.1, y.2.val)))
  continuous_toFun := by
    have h : Continuous (fun x : ↥(Dᶜ : Set X) => e x.val) := e.continuous.comp continuous_subtype_val
    exact h.fst.prodMk (h.snd.subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact e.symm.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- The local output of isotopy for the compactified pair gives a
trivialization over the same neighbourhood, with the same projection. -/
theorem open_family (p : X → B) (D : Set X) (E : Set F)
    (charts : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ e : ↥(p ⁻¹' U) ≃ₜ ↥U × F,
        (∀ x, (e x).1.val = p x.val) ∧
        (∀ x, x.val ∈ D ↔ (e x).2 ∈ E)) :
    ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧
      ∃ t : ↥((Subtype.val ⁻¹' D : Set ↥(p ⁻¹' U))ᶜ) ≃ₜ ↥U × ↥(Eᶜ : Set F),
        ∀ x, (t x).1.val = p x.val.val := by
  intro b
  obtain ⟨U, ho, hb, e, hproj, pair⟩ := charts b
  exact ⟨U, ho, hb, openChart (Subtype.val ⁻¹' D) E e pair, fun x => hproj x.val⟩

end Q473Plus.Isotopy2751
