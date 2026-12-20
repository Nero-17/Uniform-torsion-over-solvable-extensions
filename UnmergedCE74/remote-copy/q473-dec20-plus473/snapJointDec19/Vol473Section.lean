import Q473Plus.Volume.SchemeFrames

open AlgebraicGeometry
namespace Q473Plus.Volume.Cartier

theorem sectionChartsOfGenericRange
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    {I : Type} (U : I → Z.Opens) [∀ j, Nonempty (U j)]
    [∀ j, Algebra ℂ Γ(Z, U j)]
    (w : I → Z.functionFieldˣ)
    (hZ : ∀ j (z : ℂ), Z.germToFunctionField (U j) (algebraMap ℂ Γ(Z, U j) z) =
      algebraMap ℂ Z.functionField z)
    (A : Submodule ℂ Z.functionField)
    (ha : A ≤ ⨅ j, LinearMap.range (genericSection Z U w j (hZ j))) :
    ∃ chart : ∀ j, A →ₗ[ℂ] Γ(Z, U j),
      (∀ t j, genericSection Z U w j (hZ j) (chart j t) = A.subtype t) ∧
      Function.Injective A.subtype ∧
      ∀ j, Function.Injective (chart j) := by
  classical
  have localInj : ∀ j, Function.Injective (genericSection Z U w j (hZ j)) := by
    intro j s t he
    apply Z.germToFunctionField_injective (U j)
    exact mul_left_cancel₀ (w j).ne_zero he
  have lift : ∀ j (t : A), ∃ s, genericSection Z U w j (hZ j) s = A.subtype t := by
    intro j t
    exact (ha.trans (iInf_le _ j)) t.property
  choose f hf using lift
  let chart : ∀ j, A →ₗ[ℂ] Γ(Z, U j) := fun j =>
    { toFun := f j
      map_add' := by
        intro s t
        apply localInj j
        simp only [hf, map_add]
      map_smul' := by
        intro c t
        apply localInj j
        simp only [RingHom.id_apply, hf, map_smul] }
  refine ⟨chart, fun t j => hf j t, Subtype.val_injective, ?_⟩
  intro j s t he
  apply Subtype.ext
  exact (hf j s).symm.trans ((congrArg (genericSection Z U w j (hZ j)) he).trans (hf j t))

noncomputable def sectionRegularRing
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    (U : Z.Opens) [Nonempty U] [Algebra ℂ Γ(Z, U)]
    (h : ∀ z : ℂ, Z.germToFunctionField U (algebraMap ℂ Γ(Z, U) z) =
      algebraMap ℂ Z.functionField z) : Subalgebra ℂ Z.functionField :=
  ({ toRingHom := (Z.germToFunctionField U).hom
     commutes' := h } : Γ(Z, U) →ₐ[ℂ] Z.functionField).range

theorem sectionGlueOfGenericRange
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    {I : Type} (U : I → Z.Opens) [∀ j, Nonempty (U j)]
    [∀ j, Algebra ℂ Γ(Z, U j)]
    (w : I → Z.functionFieldˣ)
    (hZ : ∀ j (z : ℂ), Z.germToFunctionField (U j) (algebraMap ℂ Γ(Z, U j) z) =
      algebraMap ℂ Z.functionField z)
    (z : Z.functionField)
    (hz : ∀ j, (↑(w j) : Z.functionField)⁻¹ * z ∈ sectionRegularRing Z (U j) (hZ j)) :
    z ∈ LinearMap.range
      (⨅ j, LinearMap.range (genericSection Z U w j (hZ j))).subtype := by
  suffices h : z ∈ ⨅ j, LinearMap.range (genericSection Z U w j (hZ j)) from
    ⟨⟨z, h⟩, rfl⟩
  rw [← Submodule.span_singleton_le_iff_mem]
  apply le_iInf
  intro j
  rw [Submodule.span_singleton_le_iff_mem]
  obtain ⟨s, hs⟩ := hz j
  refine ⟨s, ?_⟩
  change (↑(w j) : Z.functionField) * Z.germToFunctionField (U j) s = z
  change Z.germToFunctionField (U j) s = (↑(w j) : Z.functionField)⁻¹ * z at hs
  rw [hs, mul_inv_cancel_left₀ (w j).ne_zero]

end Q473Plus.Volume.Cartier
