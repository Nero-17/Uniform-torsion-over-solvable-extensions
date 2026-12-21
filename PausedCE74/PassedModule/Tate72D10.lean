import Tate70C10

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} (U : PullbackModel A (residueSpecMap K L))
    {g p : ℕ} [Fact p.Prime]

theorem comparison_action_D10
    (F G : geometricTate U.variety p ≃ₗ[ℤ_[p]] geometricTate A p)
    (hF : ∀ x n, ((F x).val n).val = residuePointEquiv U (x.val n).val)
    (hG : ∀ x n, ((G x).val n).val = residuePointEquiv U (x.val n).val)
    (s : Gal L) (x : geometricTate A p) :
    F (primaryGaloisRep U.variety p s (F.symm x)) =
      G (primaryGaloisRep U.variety p s (G.symm x)) := by
  rw [comparison_unique_C10 U F G hF hG]

theorem frame_action_unique_D10
    (w v : geometricTate U.variety p ≃ₗ[ℤ_[p]] (FourPairs (Fin (2*g)) → ℤ_[p]))
    (h : ∀ x n, residuePointEquiv U ((w.symm x).val n).val =
      residuePointEquiv U ((v.symm x).val n).val)
    (R S : Gal L → (FourPairs (Fin (2*g)) → ℤ_[p]) → (FourPairs (Fin (2*g)) → ℤ_[p]))
    (hw : ∀ s x, w (primaryGaloisRep U.variety p s x) = R s (w x))
    (hv : ∀ s x, v (primaryGaloisRep U.variety p s x) = S s (v x)) :
    R = S := by
  have eq := frame_unique_C10 U w v h
  subst v
  funext s y
  obtain ⟨x, rfl⟩ := w.surjective y
  exact (hw s x).symm.trans (hv s x)

end Q473Plus
