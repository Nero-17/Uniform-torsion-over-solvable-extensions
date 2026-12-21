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
  apply isUnit_mul_iff.mp
  rw [IsLocalization.Away.mul_invSelf]
  exact isUnit_one
end

theorem refinedIsoExists (d z : sumPairRing) :
    ∃ e : refinedSecondRing d z ≃ₐ[ℚ] Localization.Away (inverseRefinedDen d z),
      ∀ a, e (refinedSecondMap d z (refinedFirstMap d a)) =
        algebraMap sumPairRing (Localization.Away (inverseRefinedDen d z)) a := by
  let k := IsScalarTower.toAlgHom ℚ sumPairRing
    (Localization.Away (inverseRefinedDen d z))
  have hk : IsUnit (k d * k (refinedSecondFactor d z)) := by
    rw [← map_mul]
    exact (awayUnits473 (inverseRefinedDen d z)).1
  obtain ⟨p, hp⟩ := awayLift473 d k (isUnit_mul_iff.mp hk).1
  change ∀ a, p (refinedFirstMap d a) = k a at hp
  have hn : IsUnit (p (refinedNormalNum d z)) := by
    unfold refinedNormalNum
    rw [map_mul, map_pow, hp]
    exact (isUnit_mul_iff.mp hk).2.mul (((awayUnits473 d).2.map p).pow 2)
  obtain ⟨F, hF⟩ := awayLift473 (refinedNormalNum d z) p hn
  change ∀ b, F (refinedSecondMap d z b) = p b at hF
  let j := (refinedSecondMap d z).comp (refinedFirstMap d)
  have hu : IsUnit (refinedSecondMap d z (refinedNormalNum d z)) :=
    (awayUnits473 (refinedNormalNum d z)).1
  unfold refinedNormalNum at hu
  rw [map_mul] at hu
  have hj : IsUnit (j (inverseRefinedDen d z)) := by
    change IsUnit (j (d * refinedSecondFactor d z))
    rw [map_mul]
    exact ((awayUnits473 d).1.map (refinedSecondMap d z)).mul
      (isUnit_mul_iff.mp hu).1
  obtain ⟨G, hG⟩ := awayLift473 (inverseRefinedDen d z) j hj
  change ∀ a, G (k a) = j a at hG
  have l : G.comp F = AlgHom.id ℚ (refinedSecondRing d z) := by
    apply awayExt473 (refinedNormalNum d z)
    have h : G.comp p = refinedSecondMap d z := by
      apply awayExt473 d
      intro a
      change G (p (refinedFirstMap d a)) = j a
      rw [hp, hG]
    intro b
    change G (F (refinedSecondMap d z b)) = refinedSecondMap d z b
    rw [hF]
    exact DFunLike.congr_fun h b
  have r : F.comp G = AlgHom.id ℚ (Localization.Away (inverseRefinedDen d z)) := by
    apply awayExt473 (inverseRefinedDen d z)
    intro a
    change F (G (k a)) = k a
    rw [hG]
    exact (hF (refinedFirstMap d a)).trans (hp a)
  let e : refinedSecondRing d z ≃ₐ[ℚ] Localization.Away (inverseRefinedDen d z) :=
    { F with
      invFun := G
      left_inv := fun b => DFunLike.congr_fun l b
      right_inv := fun a => DFunLike.congr_fun r a }
  exact ⟨e, fun a => (hF (refinedFirstMap d a)).trans (hp a)⟩

theorem refinedIsoPoint {L : Type} [Field L] [Algebra ℚ L]
    (f : sumPairRing →ₐ[ℚ] L) (d z : sumPairRing)
    (hu : IsUnit (f (inverseRefinedDen d z))) :
    ∃ g : Localization.Away (inverseRefinedDen d z) →ₐ[ℚ] L,
      ∀ a, g (algebraMap sumPairRing (Localization.Away (inverseRefinedDen d z)) a) =
        f a := by
  obtain ⟨e, he⟩ := refinedIsoExists d z
  obtain ⟨_, _, p, hp, _, h, hh, _, _⟩ := refined_inverse_two_lifts f d z hu
  refine ⟨h.comp e.symm.toAlgHom, fun a => ?_⟩
  rw [← he a, AlgHom.comp_apply, AlgEquiv.coe_algHom, AlgEquiv.symm_apply_apply,
    hh, hp]

end Q473.Legendre473
