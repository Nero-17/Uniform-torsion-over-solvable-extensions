import s04_1264_field_kernel

namespace Q473.L1264

theorem restriction_surj
    {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [CharZero F] [IsAlgClosure F Ω]
    {T ι : Type*} [Finite T] [Finite ι] [MulAction (Ω ≃ₐ[F] Ω) T]
    (c : T → ι → Ω) (hc : Function.Injective c)
    (he : ∀ (σ : Ω ≃ₐ[F] Ω) t i, c (σ • t) i = σ (c t i)) :
    let E := IntermediateField.adjoin F (Set.range fun p : T × ι => c p.1 p.2)
    FiniteDimensional F E ∧ IsGalois F E ∧
    ∃ r : (Ω ≃ₐ[F] Ω) →* (E ≃ₐ[F] E), Function.Surjective r ∧
      (∀ σ (x : E), (r σ x : Ω) = σ (x : Ω)) ∧
      (∀ σ, σ ∈ r.ker ↔ ∀ t : T, σ • t = t) := by
  let v : T × ι → Ω := fun p => c p.1 p.2
  let E := IntermediateField.adjoin F (Set.range v)
  letI : Finite (Set.range v) := (Set.finite_range v).to_subtype
  haveI : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin (K := F) (S := Set.range v)
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral)
  have fix (σ : Ω ≃ₐ[F] Ω) : σ ∈ E.fixingSubgroup ↔ ∀ t : T, σ • t = t :=
    (IntermediateField.mem_fixingSubgroup_iff E σ).trans
      (fixes_coordinate_field_iff c hc he σ)
  haveI : IsGalois F E := by
    apply (InfiniteGalois.normal_iff_isGalois E).mp
    constructor
    intro σ hσ τ
    apply (fix _).mpr
    intro t
    rw [mul_smul, mul_smul, (fix σ).mp hσ, smul_inv_smul]
  let r : (Ω ≃ₐ[F] Ω) →* (E ≃ₐ[F] E) := AlgEquiv.restrictNormalHom E
  refine ⟨inferInstance, inferInstance, r, AlgEquiv.restrictNormalHom_surjective Ω, ?_, ?_⟩
  · intro σ x
    change (↑(AlgEquiv.restrictNormalHom E σ x) : Ω) = σ (x : Ω)
    rw [AlgEquiv.restrictNormalHom_apply] <;> exact σ.restrictNormal_commutes E x
  · intro σ
    change σ ∈ (AlgEquiv.restrictNormalHom E (F := F) (K₁ := Ω)).ker ↔ _
    rw [E.restrictNormalHom_ker]
    exact fix σ

end Q473.L1264
