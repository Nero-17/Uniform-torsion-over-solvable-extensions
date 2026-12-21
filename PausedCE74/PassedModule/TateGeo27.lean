import TateGeo22
import TateGeo23
import Q473Plus.TateAction

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Matrix
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (B : AbelianVariety K)
  {N : Type} [Fintype N] [DecidableEq N]

noncomputable def forgetPrimary27 :
    geometricTate B p ≃+ fullTate B.Points p where
  toFun x := ⟨fun n => (x.val n).val, congrArg Subtype.val x.property.1,
    fun n => congrArg Subtype.val (x.property.2 n), rfl⟩
  invFun x := ⟨fun n => ⟨x.val n, n, (component x n).property⟩,
    Subtype.ext x.property.1, fun n => Subtype.ext (x.property.2.1 n)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

noncomputable def geometricBasis27 (E : LayerCoordinates p N B.Points) :
    geometricTate B p ≃ₗ[ℤ_[p]] (N → ℤ_[p]) where
  __ := (forgetPrimary27 B).trans (tateCoordEquiv E)
  map_smul' a x := by
    funext j
    apply padic_ext_positive
    intro n hn
    change PadicInt.toZModPow n (tateCoord E (forgetPrimary27 B (a • x)) j) =
      PadicInt.toZModPow n (a * tateCoord E (forgetPrimary27 B x) j)
    have h : component (forgetPrimary27 B (a • x)) n =
        (PadicInt.toZModPow n a).val • component (forgetPrimary27 B x) n := by
      apply Subtype.ext
      exact congrArg (fun z : ↥(primary p B.Points) => z.val) (scalarLevel a x n)
    rw [tateCoord_spec E _ n hn j, h, map_nsmul, Pi.smul_apply, nsmul_eq_mul,
      ZMod.natCast_zmod_val, map_mul, tateCoord_spec E _ n hn j]

theorem geometricBasis27_action (E : LayerCoordinates p N B.Points)
    (s : Gal K) (x : N → ℤ_[p]) :
    (geometricBasis27 B E).symm ((LayerCoordinates.representation (Gal K) E s).val *ᵥ x) =
      primaryGaloisRep B p s ((geometricBasis27 B E).symm x) := by
  let e := geometricBasis27 B E
  have h (v : geometricTate B p) :
      (LayerCoordinates.representation (Gal K) E s).val *ᵥ e v =
        e (primaryGaloisRep B p s v) :=
    tateCoord_action E s (forgetPrimary27 B v)
      (forgetPrimary27 B (primaryGaloisRep B p s v)) (fun _ => rfl)
  apply e.injective
  change e (e.symm _) = e (primaryGaloisRep B p s (e.symm x))
  rw [e.apply_symm_apply, ← h, e.apply_symm_apply]

theorem zarhin_actual_bases27 {g d : ℕ} (analytic : GeometricUniformisation)
    (i : Member g d) (D F : AbelianVariety i.K) (dim : D.dim = i.variety.dim)
    (split : geometricTate F p ≃ₗ[ℤ_[p]]
      (Fin 4 → geometricTate i.variety p × geometricTate D p))
    (left : ∀ s y j, (split (primaryGaloisRep F p s y) j).1 =
      primaryGaloisRep i.variety p s (split y j).1)
    (right : ∀ s y j, (split (primaryGaloisRep F p s y) j).2 =
      primaryGaloisRep D p s (split y j).2) :
    ∃ w : (FourPairs (Fin (2*g)) → ℤ_[p]) ≃ₗ[ℤ_[p]] geometricTate F p,
      ∀ s x, w ((zarhinRep analytic i (partnerTateRep22 analytic p i D dim) s).val *ᵥ x) =
        primaryGaloisRep F p s (w x) := by
  obtain ⟨w, _, hw⟩ := zarhinFiberIntertwiner23 analytic i D F
    (partnerTateRep22 analytic p i D dim)
    (geometricBasis27 i.variety (actualCoordinates analytic p i)).symm
    (geometricBasis27 D (partnerCoordinates22 analytic p i D dim)).symm split
    (geometricBasis27_action i.variety (actualCoordinates analytic p i))
    (geometricBasis27_action D (partnerCoordinates22 analytic p i D dim)) left right
  exact ⟨w, hw⟩

end Q473Plus

