import TowerImageSequence
import TowerRingExact
namespace Q473Plus.Cad.LocalCoefficients
set_option maxHeartbeats 2400000
variable {K P R : Type} [Field K] [Algebra ℂ K] [AddCommGroup P] [Module ℂ P]
  [CommRing R] [Algebra ℂ R] (D : LocalCoefficients ℂ K P)

theorem ring_image_embedding (x : R) (W : Submodule ℂ R)
    (lift : P →ₗ[ℂ] W)
    (chart : ∀ i j, D.x i ≠ 0 → D.v i j ≠ 0 →
      ∃ e : R →ₐ[ℂ] Algebra.adjoin ℂ (insert (D.v i j)⁻¹ (Set.range fun t => D.x t / D.x i)),
        e x = D.h i j ∧ ∀ z, ∃ c, D.a i j z = e (lift z) * c) :
    ∃ f : LinearMap.range D.trim.residues →ₗ[ℂ]
      LinearMap.range ((Ideal.Quotient.mkₐ ℂ (Ideal.span {x})).toLinearMap.comp W.subtype),
      Function.Injective f := by
  let restr := (Ideal.Quotient.mkₐ ℂ (Ideal.span {x})).toLinearMap.comp W.subtype
  apply D.trim.residue_embedding (restr.rangeRestrict.comp lift)
  intro z hz i j
  by_cases bad : D.x i = 0 ∨ D.v i j = 0
  · rw [D.trim_inactive i j bad, LinearMap.zero_apply]
    exact dvd_zero _
  obtain ⟨hi, hj⟩ := not_or.mp bad
  rw [D.trim_active i j hi hj]
  obtain ⟨e, he, coeff⟩ := chart i j hi hj
  have hzero : restr (lift z) = 0 := congrArg Subtype.val hz
  have hm : (lift z).val ∈ Ideal.span {x} := Ideal.Quotient.eq_zero_iff_mem.mp hzero
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hm
  obtain ⟨c, hc⟩ := coeff z
  change D.h i j ∣ D.a i j z
  exact ⟨e w * c, by rw [hc, hw, map_mul, he, mul_assoc]⟩
end Q473Plus.Cad.LocalCoefficients
