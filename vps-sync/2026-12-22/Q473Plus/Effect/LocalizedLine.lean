import Q473Plus.Effect.LineLocalization

namespace Q473Plus.Effect.Degree

variable {K ι : Type} [Field K] (v : ι → K) (A B : Subring K) (h : A ≤ B)

noncomputable def lineRestriction (h : A ≤ B) : Submodule A K where
  carrier := ↑(Submodule.span B (Set.range v))
  zero_mem' := (Submodule.span B (Set.range v)).zero_mem
  add_mem' := (Submodule.span B (Set.range v)).add_mem
  smul_mem' a _ hx := (Submodule.span B (Set.range v)).smul_mem (⟨a.val,h a.property⟩ : B) hx

noncomputable def lineInclusion (h : A ≤ B) :
    Submodule.span A (Set.range v) →ₗ[A] lineRestriction v A B h :=
  Submodule.inclusion (Submodule.span_le.mpr fun _ hx =>
    show _ ∈ Submodule.span B (Set.range v) from Submodule.subset_span hx)

theorem localized_line (M : Submonoid A)
    (clear : ∀ b : B, ∃ s : M, ((s.val : A) : K) * (b : K) ∈ A)
    (units : ∀ s : M, (s.val : K)⁻¹ ∈ B) (nz : ∀ s : M, (s.val : K) ≠ 0) :
    IsLocalizedModule M (lineInclusion v A B h) where
  map_units s := by
    apply (Module.End.isUnit_iff _).mpr
    constructor
    · intro x y he
      apply Subtype.ext
      apply mul_left_cancel₀ (nz s)
      exact congrArg (fun t : lineRestriction v A B h => t.val) he
    · intro y
      have hy : (s.val : K)⁻¹ * y.val ∈ Submodule.span B (Set.range v) :=
        (Submodule.span B (Set.range v)).smul_mem (⟨_,units s⟩ : B) y.property
      refine ⟨⟨_,hy⟩,Subtype.ext ?_⟩
      change (s.val : K) * ((s.val : K)⁻¹ * y.val) = y.val
      rw [← mul_assoc,mul_inv_cancel₀ (nz s),one_mul]
  surj y := by
    obtain ⟨s,hs⟩ := line_denominator v A B M clear y.val y.property
    exact ⟨(⟨_,hs⟩,s),Subtype.ext rfl⟩
  exists_of_eq := by
    intro x y he
    have eq : x = y := Subtype.ext (congrArg (fun t : lineRestriction v A B h => t.val) he)
    exact ⟨1,congrArg (fun z => (1 : M) • z) eq⟩

end Q473Plus.Effect.Degree

