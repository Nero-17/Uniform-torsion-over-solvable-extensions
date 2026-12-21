import MetricMarkingFixed

open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
namespace Q473Plus.Effect.RankTables

variable {K : Type} [Field K] (A : AbelianVariety K)
  {H : Type} [AddCommGroup H] (m : H ≃+ ↥(division A.Points 3))

noncomputable def geo7Point (s : Field.absoluteGaloisGroup K)
    (x : ↥(division A.Points 3)) : ↥(division A.Points 3) :=
  ⟨s • x.val, by
    change (3 : ℕ) • (s • x.val) = 0
    rw [smul_comm, show (3 : ℕ) • x.val = 0 from x.property, smul_zero]⟩

noncomputable def geo7Perm (s : Field.absoluteGaloisGroup K) : Equiv.Perm H where
  toFun w := m.symm (geo7Point A s (m w))
  invFun w := m.symm (geo7Point A s⁻¹ (m w))
  left_inv w := by
    simp only [AddEquiv.apply_symm_apply]
    apply m.injective
    rw [AddEquiv.apply_symm_apply]
    exact Subtype.ext (inv_smul_smul s (m w).val)
  right_inv w := by
    simp only [AddEquiv.apply_symm_apply]
    apply m.injective
    rw [AddEquiv.apply_symm_apply]
    exact Subtype.ext (smul_inv_smul s (m w).val)

theorem geo7_apply (s : Field.absoluteGaloisGroup K) (w : H) :
    (m (geo7Perm A m s w)).val = s • (m w).val :=
  congrArg Subtype.val (m.apply_symm_apply (geo7Point A s (m w)))

noncomputable def geo7Rep : Field.absoluteGaloisGroup K →* Equiv.Perm H where
  toFun := geo7Perm A m
  map_one' := by
    ext w
    apply m.injective
    apply Subtype.ext
    rw [geo7_apply, one_smul]
    rfl
  map_mul' s t := by
    ext w
    apply m.injective
    apply Subtype.ext
    change (m (geo7Perm A m (s * t) w)).val =
      (m (geo7Perm A m s (geo7Perm A m t w))).val
    rw [geo7_apply, geo7_apply, geo7_apply, mul_smul]

theorem geo7_kernel : (geo7Rep A m).ker = metricLevelStabilizer A 3 := by
  ext s
  rw [MonoidHom.mem_ker, metric_marking_fixed A 3 m s]
  constructor
  · intro h w
    rw [← geo7_apply A m s w]
    change (m (geo7Rep A m s w)).val = (m w).val
    rw [h]
    rfl
  · intro h
    ext w
    apply m.injective
    apply Subtype.ext
    exact (geo7_apply A m s w).trans (h w)

end Q473Plus.Effect.RankTables

