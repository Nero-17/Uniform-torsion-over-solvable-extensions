import Mathlib

open Module LinearMap Submodule

theorem s06_17641_conditional {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (x y : Module.End K V)
    (hx : finrank K (LinearMap.range x) = 1)
    (ht : LinearMap.trace K V (x * y) = 1) :
    (∃ (v : V) (f : V →ₗ[K] K), x = f.smulRight v) ∧
    (x * y) ^ 2 = x * y ∧ x * y ≠ 0 ∧
    finrank K (LinearMap.range (x * y)) = 1 := by
  obtain ⟨u, hu, hall⟩ := finrank_eq_one_iff'.mp hx
  let v : V := u.val
  have hv : v ≠ 0 := fun h => hu (Subtype.ext h)
  have hmul (w : V) : ∃ a : K, a • v = x w := by
    obtain ⟨a, ha⟩ := hall (x.rangeRestrict w)
    exact ⟨a, congrArg Subtype.val ha⟩
  choose c hc using hmul
  let f : V →ₗ[K] K :=
    { toFun := c
      map_add' := by
        intro a b
        apply smul_left_injective K hv
        change c (a + b) • v = (c a + c b) • v
        rw [add_smul, hc, hc, hc, map_add]
      map_smul' := by
        intro r a
        apply smul_left_injective K hv
        change c (r • a) • v = (r * c a) • v
        rw [mul_smul, hc, hc, map_smul] }
  have hf (w : V) : f w • v = x w := hc w
  refine ⟨⟨v, f, LinearMap.ext fun w => (hf w).symm⟩, ?_⟩
  let g := f.comp y
  have he : x * y = g.smulRight v := LinearMap.ext fun w => (hf (y w)).symm
  rw [he, LinearMap.trace_smulRight] at ht
  rw [he]
  have hfix : g.smulRight v v = v := by simp [ht]
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_two]
    apply LinearMap.ext
    intro w
    change g.smulRight v (g w • v) = g w • v
    rw [map_smul, hfix]
  · intro hz
    rw [hz] at hfix
    exact hv hfix.symm
  · have hr : LinearMap.range (g.smulRight v) = Submodule.span K {v} := by
      apply le_antisymm
      · rintro _ ⟨w, rfl⟩
        exact Submodule.mem_span_singleton.mpr ⟨g w, rfl⟩
      · apply Submodule.span_le.mpr
        intro w hw
        obtain rfl : w = v := Set.mem_singleton_iff.mp hw
        exact ⟨v, hfix⟩
    rw [hr, finrank_span_singleton hv]
