import Legendre473RefinedTwoLifts

noncomputable section
namespace Q473.Legendre473

section
variable {R T : Type} [CommRing R] [CommRing T] [Algebra ℚ R] [Algebra ℚ T]

private theorem awayExt473 (d : R) (f g : Localization.Away d →ₐ[ℚ] T)
    (h : ∀ a, f (algebraMap R (Localization.Away d) a) =
      g (algebraMap R (Localization.Away d) a)) : f = g := by
  have e : f.toRingHom = g.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    exact RingHom.ext h
  exact AlgHom.ext fun a => DFunLike.congr_fun e a

private theorem awayLift473 (d : R) (f : R →ₐ[ℚ] T) (hd : IsUnit (f d)) :
    ∃ g : Localization.Away d →ₐ[ℚ] T,
      ∀ a, g (algebraMap R (Localization.Away d) a) = f a := by
  refine ⟨IsLocalization.Away.liftAlgHom d hd, fun a => ?_⟩
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

private theorem awayUnits473 (d : R) :
    IsUnit (algebraMap R (Localization.Away d) d) ∧
    IsUnit (IsLocalization.Away.invSelf (S := Localization.Away d) d) := by
  apply refinedUnitFactors473 _ _
  rw [IsLocalization.Away.mul_invSelf]
  exact isUnit_one
end

private theorem refinedIsoGeneric473 {A : Type} [CommRing A] [Algebra ℚ A] (d w : A) :
    ∃ e : Localization.Away (refinedNumGeneric473 d w) ≃ₐ[ℚ] Localization.Away (d * w),
      ∀ a, e (refinedFirstGeneric473 (refinedNumGeneric473 d w) (refinedFirstGeneric473 d a)) =
        algebraMap A (Localization.Away (d * w)) a := by
  let k := IsScalarTower.toAlgHom ℚ A
    (Localization.Away (d * w))
  have hk : IsUnit (k d * k (w)) := by
    rw [← map_mul]
    exact (awayUnits473 (d * w)).1
  obtain ⟨p, hp⟩ := awayLift473 d k (refinedUnitFactors473 _ _ hk).1
  change ∀ a, p (refinedFirstGeneric473 d a) = k a at hp
  have hn : IsUnit (p (refinedNumGeneric473 d w)) := by
    unfold refinedNumGeneric473
    rw [map_mul, map_pow, hp]
    exact (refinedUnitFactors473 _ _ hk).2.mul (((awayUnits473 d).2.map p).pow 2)
  obtain ⟨F, hF⟩ := awayLift473 (refinedNumGeneric473 d w) p hn
  change ∀ b, F (refinedFirstGeneric473 (refinedNumGeneric473 d w) b) = p b at hF
  let j := (refinedFirstGeneric473 (refinedNumGeneric473 d w)).comp (refinedFirstGeneric473 d)
  have hu : IsUnit (refinedFirstGeneric473 (refinedNumGeneric473 d w) (refinedNumGeneric473 d w)) :=
    (awayUnits473 (refinedNumGeneric473 d w)).1
  unfold refinedNumGeneric473 at hu
  rw [map_mul] at hu
  have hj : IsUnit (j (d * w)) := by
    rw [map_mul]
    exact ((awayUnits473 d).1.map (refinedFirstGeneric473 (refinedNumGeneric473 d w))).mul
      (refinedUnitFactors473 _ _ hu).1
  obtain ⟨G, hG⟩ := awayLift473 (d * w) j hj
  change ∀ a, G (k a) = j a at hG
  have l : G.comp F = AlgHom.id ℚ (Localization.Away (refinedNumGeneric473 d w)) := by
    apply awayExt473 (refinedNumGeneric473 d w)
    have h : G.comp p = refinedFirstGeneric473 (refinedNumGeneric473 d w) := by
      apply awayExt473 d
      intro a
      change G (p (refinedFirstGeneric473 d a)) = j a
      rw [hp, hG]
    intro b
    change G (F (refinedFirstGeneric473 (refinedNumGeneric473 d w) b)) = refinedFirstGeneric473 (refinedNumGeneric473 d w) b
    rw [hF]
    exact DFunLike.congr_fun h b
  have r : F.comp G = AlgHom.id ℚ (Localization.Away (d * w)) := by
    apply awayExt473 (d * w)
    intro a
    change F (G (k a)) = k a
    rw [hG]
    exact (hF (refinedFirstGeneric473 d a)).trans (hp a)
  let e : Localization.Away (refinedNumGeneric473 d w) ≃ₐ[ℚ] Localization.Away (d * w) :=
    { F with
      invFun := G
      left_inv := fun b => DFunLike.congr_fun l b
      right_inv := fun a => DFunLike.congr_fun r a }
  exact ⟨e, fun a => (hF (refinedFirstGeneric473 d a)).trans (hp a)⟩

theorem refinedIsoExists (d z : sumPairRing) :
    ∃ e : refinedSecondRing d z ≃ₐ[ℚ] Localization.Away (inverseRefinedDen d z),
      ∀ a, e (refinedSecondMap d z (refinedFirstMap d a)) =
        refinedAwayMap473 (inverseRefinedDen d z) a := by
  exact refinedIsoGeneric473 (A := sumPairRing) d (refinedSecondFactor d z)

theorem refinedIsoPoint {L : Type} [Field L] [Algebra ℚ L]
    (f : sumPairRing →ₐ[ℚ] L) (d z : sumPairRing)
    (hu : IsUnit (f (inverseRefinedDen d z))) :
    ∃ g : Localization.Away (inverseRefinedDen d z) →ₐ[ℚ] L,
      ∀ a, g (refinedAwayMap473 (inverseRefinedDen d z) a) =
        f a := by
  obtain ⟨e, he⟩ := refinedIsoExists d z
  obtain ⟨_, _, p, hp, _, h, hh, _, _⟩ := refined_inverse_two_lifts f d z hu
  refine ⟨h.comp e.symm.toAlgHom, fun a => ?_⟩
  rw [← he a, AlgHom.comp_apply, AlgEquiv.coe_algHom, AlgEquiv.symm_apply_apply,
    hh, hp]

end Q473.Legendre473
