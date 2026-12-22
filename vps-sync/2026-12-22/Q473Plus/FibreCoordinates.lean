import Q473Plus.FiniteFibres
import Q473Plus.Surface.BlockForm
namespace Q473Plus
open Matrix

theorem matrix_of_fibre {I X : Type} [Fintype I] [DecidableEq I]
    {m : ℕ} [NeZero m] (f g : X → GeneralLinearGroup I (ZMod m))
    (e : (I → ZMod m) ≃+ (I → ZMod m))
    (comm : ∀ x v, e ((f x).val *ᵥ v) = (g x).val *ᵥ (e v)) :
    ∃ b : GeneralLinearGroup I (ZMod m), ∀ x, b * f x = g x * b := by
  let t : (I → ZMod m) ≃ₗ[ZMod m] (I → ZMod m) :=
    { e with
      map_smul' := by
        intro r v
        change e (r • v) = r • e v
        conv_lhs => rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul, map_nsmul]
        rw [← Nat.cast_smul_eq_nsmul (R := ZMod m), ZMod.natCast_zmod_val] }
  obtain ⟨b,hb⟩ := Surface.matrix_of_equiv (ZMod m) t
  refine ⟨b,fun x => Units.ext ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  change (b.val * (f x).val) *ᵥ _ = ((g x).val * b.val) *ᵥ _
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hb,hb]
  exact comm x _
end Q473Plus
