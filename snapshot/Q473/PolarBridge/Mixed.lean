import Q473.PolarBridge.Shear

namespace Q473.PolarBridge

open Q473.Polar

noncomputable section

variable {A : Type*} [NormedRing A] [Algebra ℚ A] {P : ℕ}

/-- Put the two short blocks into four coordinates after the integral change of basis. -/
def mixedMap (L : AddSubgroup A) (r : ℝ) (s : PolarPrime P) :
    (↥((L.prod L) ⊓ ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup) ×
     ↥((L.prod L) ⊓ ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup)) →+
      (Fin 4 → A) where
  toFun v := pairEquiv A (polarMix s.a s.c (v.1.val, v.2.val))
  map_zero' := by
    change pairEquiv A (polarMix s.a s.c (0 : (A × A) × (A × A))) = 0
    rw [map_zero, map_zero]
  map_add' u v := by
    change pairEquiv A (polarMix s.a s.c ((u.1.val, u.2.val) + (v.1.val, v.2.val))) = _
    rw [map_add, map_add]

theorem mixedMap_apply (L : AddSubgroup A) (r : ℝ) (s : PolarPrime P)
    (x y : ↥((L.prod L) ⊓ ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup)) :
    mixedMap L r s (x, y) = pairEquiv A (polarMix s.a s.c (x.val, y.val)) := rfl

theorem mixedMap_range (L : AddSubgroup A) (r : ℝ) (s : PolarPrime P) :
    (mixedMap L r s).range = fourthLattice L ⊓ (fourthShort L r).toAddSubgroup := by
  apply AddSubgroup.ext
  intro v
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    rw [mixedMap_apply]
    constructor
    · apply (pairEquiv_mem_fourthLattice L _).mpr
      exact polarMix_mem s.a s.c (L.prod L)
        (AddSubgroup.mem_prod.mpr ⟨x.property.1, y.property.1⟩)
    · apply (pairEquiv_mem_fourthShort L r _).mpr
      exact polarMix_mem s.a s.c ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup
        (AddSubgroup.mem_prod.mpr ⟨x.property.2, y.property.2⟩)
  · intro hv
    obtain ⟨u, rfl⟩ := (pairEquiv A).surjective v
    obtain ⟨hx, hy⟩ := AddSubgroup.mem_prod.mp
      (polarUnmix_mem s.a s.c (L.prod L) ((pairEquiv_mem_fourthLattice L u).mp hv.1))
    obtain ⟨sx, sy⟩ := AddSubgroup.mem_prod.mp
      (polarUnmix_mem s.a s.c ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup
        ((pairEquiv_mem_fourthShort L r u).mp hv.2))
    refine ⟨(⟨(polarUnmix s.a s.c u).1, hx, sx⟩,
      ⟨(polarUnmix s.a s.c u).2, hy, sy⟩), ?_⟩
    exact congrArg (pairEquiv A) (polarMix_unmix s.a s.c u)

end

end Q473.PolarBridge
