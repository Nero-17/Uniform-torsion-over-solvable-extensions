import Tate90H7

namespace Q473Plus.Regular80F7
open scoped TensorProduct

variable {k L G : Type} [Field k] [Field L] [Algebra k L] [Group G]
    (V : Submodule k (G → L))
    (e : (L ⊗[k] V) ≃ₗ[L] (G → L))
    (pure : ∀ (c : L) (v : V), e (c ⊗ₜ[k] v) = c • v.val)

include pure in
theorem span94J7 : Submodule.span L (V : Set (G → L)) = ⊤ := by
  apply top_unique
  intro w hw
  clear hw
  obtain ⟨z, rfl⟩ := e.surjective w
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | tmul c v =>
    rw [pure]
    exact Submodule.smul_mem _ c (Submodule.subset_span v.property)
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

include pure in
theorem twistedPoint94J7 [Infinite k] [Finite G] :
    ∃ v : V, evalPoint84 L G v.val ∈ freeOpen84 L G ∧
      ∀ g : G, right L G g v.val = v.val → g = 1 := by
  obtain ⟨w, hw, ho⟩ := twistFree90H7 V (span94J7 V e pure)
  exact ⟨⟨w, hw⟩, ho, (evalPoint84_mem L G w).mp ho⟩

theorem twistedFrame94J7 [Infinite k] (g : ℕ)
    (U : Submodule k (Matrix.GeneralLinearGroup (Fin (2*g)) (ZMod 3) → L))
    (f : (L ⊗[k] U) ≃ₗ[L] (Matrix.GeneralLinearGroup (Fin (2*g)) (ZMod 3) → L))
    (hf : ∀ (c : L) (u : U), f (c ⊗ₜ[k] u) = c • u.val) :
    ∃ u : U, evalPoint84 L _ u.val ∈ freeOpen84 L _ ∧
      ∀ h : Matrix.GeneralLinearGroup (Fin (2*g)) (ZMod 3),
        right L _ h u.val = u.val → h = 1 :=
  twistedPoint94J7 U f hf

end Q473Plus.Regular80F7

