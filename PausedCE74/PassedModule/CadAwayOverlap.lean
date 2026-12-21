import CadInvariantAwayPack

namespace Q473Plus.Cad

variable {A K : Type*} [CommRing A] [Field K]

private theorem cadFactorUnit2970 {R : Type*} [CommRing R] {a b : R} (h : IsUnit (a * b)) : IsUnit a := by
    obtain ⟨u, hu⟩ := h
    have eq : a * (b * ↑u⁻¹) = 1 := by rw [← mul_assoc, ← hu, Units.mul_inv]
    exact ⟨⟨a, b * ↑u⁻¹, eq, (mul_comm _ _).trans eq⟩, rfl⟩

theorem away_overlap_unique2970 (d : A) (y : A →+* K)
    (z w : Localization.Away d →+* K)
    (hz : ∀ a, z (algebraMap A (Localization.Away d) a) = y a)
    (hw : ∀ a, w (algebraMap A (Localization.Away d) a) = y a) :
    z = w := by
  apply IsLocalization.ringHom_ext (Submonoid.powers d)
  apply RingHom.ext
  intro a
  exact (hz a).trans (hw a).symm

theorem away_overlap2970 (d e : A) (y : A →+* K)
    (zd : Localization.Away d →+* K) (ze : Localization.Away e →+* K)
    (hd : ∀ a, zd (algebraMap A (Localization.Away d) a) = y a)
    (he : ∀ a, ze (algebraMap A (Localization.Away e) a) = y a) :
    ∃ (i : Localization.Away d →+* Localization.Away (d * e))
      (j : Localization.Away e →+* Localization.Away (d * e)),
      (∀ a, i (algebraMap A (Localization.Away d) a) =
        algebraMap A (Localization.Away (d * e)) a) ∧
      (∀ a, j (algebraMap A (Localization.Away e) a) =
        algebraMap A (Localization.Away (d * e)) a) ∧
      ∃! z : Localization.Away (d * e) →+* K,
        z.comp i = zd ∧ z.comp j = ze := by
  have unit (a : A) : IsUnit (algebraMap A (Localization.Away a) a) :=
    IsLocalization.map_units (Localization.Away a)
      (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)
  have ud : IsUnit (y d) := by
    rw [← hd]
    exact (unit d).map zd
  have ue : IsUnit (y e) := by
    rw [← he]
    exact (unit e).map ze
  have uy : IsUnit (y (d * e)) := by
    rw [map_mul]
    exact ud.mul ue
  have both := unit (d * e)
  rw [map_mul] at both
  have first := cadFactorUnit2970 both
  rw [mul_comm (algebraMap A (Localization.Away (d * e)) d)
    (algebraMap A (Localization.Away (d * e)) e)] at both
  have second := cadFactorUnit2970 both
  let i : Localization.Away d →+* Localization.Away (d * e) :=
    IsLocalization.Away.lift d first
  let j : Localization.Away e →+* Localization.Away (d * e) :=
    IsLocalization.Away.lift e second
  let z : Localization.Away (d * e) →+* K := IsLocalization.Away.lift (d * e) uy
  have hi (a : A) : i (algebraMap A (Localization.Away d) a) =
      algebraMap A (Localization.Away (d * e)) a := by simp [i]
  have hj (a : A) : j (algebraMap A (Localization.Away e) a) =
      algebraMap A (Localization.Away (d * e)) a := by simp [j]
  have hz (a : A) : z (algebraMap A (Localization.Away (d * e)) a) = y a := by simp [z]
  refine ⟨i, j, hi, hj, z, ⟨?_, ?_⟩, ?_⟩
  · refine away_overlap_unique2970 d y _ _ ?_ hd
    intro a
    rw [RingHom.comp_apply, hi, hz]
  · refine away_overlap_unique2970 e y _ _ ?_ he
    intro a
    rw [RingHom.comp_apply, hj, hz]
  · intro w hw
    refine away_overlap_unique2970 (d * e) y _ _ ?_ hz
    intro a
    rw [← hi]
    exact (DFunLike.congr_fun hw.1 (algebraMap A (Localization.Away d) a)).trans (hd a)

end Q473Plus.Cad

