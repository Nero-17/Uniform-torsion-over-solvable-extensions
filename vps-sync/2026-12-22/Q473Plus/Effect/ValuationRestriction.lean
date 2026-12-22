import Mathlib

namespace Q473Plus.Effect.Degree

theorem valuation_restriction {k K : Type} [Field k] [Field K] [Algebra k K]
    (F : IntermediateField k K) (O : ValuationSubring K) [IsDiscreteValuationRing O] :
    O.comap F.val.toRingHom = ⊤ ∨ IsDiscreteValuationRing (O.comap F.val.toRingHom) := by
  classical
  let R := O.comap F.val.toRingHom
  let f : R → O := fun x => ⟨F.val x.val, x.property⟩
  have liftDvd (x y : R) (h : f x ∣ f y) : x ∣ y := by
    obtain ⟨a, ha⟩ := h
    have he : F.val y.val = F.val x.val * (a : K) := congrArg Subtype.val ha
    by_cases hx : x.val = 0
    · rw [hx,map_zero,zero_mul] at he
      have hy : y = 0 := Subtype.ext (F.val.injective (he.trans (map_zero _).symm))
      rw [hy]
      exact dvd_zero _
    have mem : y.val / x.val ∈ R := by
      change F.val (y.val / x.val) ∈ O
      have hx' : F.val x.val ≠ 0 := fun e => hx (F.val.injective (e.trans (map_zero _).symm))
      rw [map_div₀,he,mul_comm,mul_div_cancel_right₀ _ hx']
      exact a.property
    exact ⟨⟨_,mem⟩,Subtype.ext (mul_div_cancel₀ _ hx).symm⟩
  haveI : IsPrincipalIdealRing R := by
    constructor
    intro I
    let D := fun x : R => Ideal.span ({f x} : Set O)
    obtain ⟨_,⟨x,hx,rfl⟩,hm⟩ := wellFounded_gt.has_min (D '' (I : Set R))
      ⟨D 0,0,I.zero_mem,rfl⟩
    refine ⟨x, le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))⟩
    intro y hy
    apply Ideal.mem_span_singleton.mpr
    apply liftDvd
    apply Ideal.span_singleton_le_span_singleton.mp
    exact le_of_not_gt (fun hgt => hm (D y) ⟨y,hy,rfl⟩ hgt)
  by_cases h : IsLocalRing.maximalIdeal R = ⊥
  · left
    apply top_unique
    intro x _
    rcases R.mem_or_inv_mem x with hx | hx
    · exact hx
    by_cases hz : x = 0
    · exact hz.symm ▸ R.zero_mem
    let a : R := ⟨_,hx⟩
    have hu : IsUnit a := by
      by_contra hn
      have hm : a ∈ IsLocalRing.maximalIdeal R := hn
      rw [h,Ideal.mem_bot] at hm
      exact inv_ne_zero hz (congrArg Subtype.val hm)
    obtain ⟨b,hb⟩ := hu.exists_right_inv
    have eq : x⁻¹ * b.val = 1 := congrArg Subtype.val hb
    have eb : b.val = x := by
      apply mul_left_cancel₀ (inv_ne_zero hz)
      rw [eq,inv_mul_cancel₀ hz]
    exact eb ▸ b.property
  · right
    exact { not_a_field' := h }

end Q473Plus.Effect.Degree

