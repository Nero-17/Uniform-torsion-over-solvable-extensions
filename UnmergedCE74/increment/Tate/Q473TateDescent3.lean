import Q473TateFiber3

namespace Q473Plus.Cad

variable {G K L : Type*} [Group G] [Field K] [Field L]

theorem regularFrame53_rebased_free (ι : K →+* L) (w : G → K) (b : G)
    (free : ∀ g : G, (∀ i, w (i * g) = w i) → g = 1) :
    ∀ g : G, (∀ i, ι (w (i * g * b)) = ι (w (i * b))) → g = 1 := by
  intro g h
  have hc : b⁻¹ * g * b = 1 := by
    apply (regularFrame53_free_iff ι w).mpr free
    intro i
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using h (i * b⁻¹)
  have he := congrArg (fun x : G => b * x * b⁻¹) hc
  simpa only [mul_assoc, mul_inv_cancel, mul_one, one_mul,
    mul_inv_cancel_left] using he

theorem regularFrame53_rebased_unique_lift (ι : K →+* L) (w t : G → K) (b : G)
    (free : ∀ g : G, (∀ i, w (i * g) = w i) → g = 1)
    (orbit : ∃ a : G, ∀ i, w (i * a) = t i) :
    ∃! g : G, ∀ i, ι (w (i * g * b)) = ι (t (i * b)) := by
  obtain ⟨a, ha⟩ := orbit
  have lift : ∀ i : G, ι (w (i * (b * a * b⁻¹) * b)) = ι (t (i * b)) := by
    intro i
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using congrArg ι (ha (i * b))
  refine ⟨b * a * b⁻¹, lift, ?_⟩
  intro g hg
  have eq : (b * a * b⁻¹)⁻¹ * g = 1 := by
    apply regularFrame53_rebased_free ι w b free
    intro i
    have h := (hg (i * (b * a * b⁻¹)⁻¹)).trans (lift (i * (b * a * b⁻¹)⁻¹)).symm
    rw [show i * (b * a * b⁻¹)⁻¹ * (b * a * b⁻¹) = i by
      rw [mul_assoc, inv_mul_cancel, mul_one]] at h
    simpa only [mul_assoc] using h
  exact (inv_mul_eq_one.mp eq).symm

end Q473Plus.Cad
