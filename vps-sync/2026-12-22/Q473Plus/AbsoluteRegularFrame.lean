import Q473Plus.RegularFrame
namespace Q473Plus
open scoped BigOperators
open IsGalois
variable {K L F : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] [Group F]

theorem regular_frame_at_one (ρ : (L ≃ₐ[K] L) →* F) :
    ∃ v : F → L, (∀ γ x, v (ρ γ * x) = γ (v x)) ∧
      ∀ u : F, v u = v 1 → u = 1 := by
  classical
  let B := IsGalois.normalBasis K L
  let v (x : F) := ∑ σ : L ≃ₐ[K] L, if ρ σ = x then B σ else 0
  refine ⟨v, ?_, ?_⟩
  · intro γ x
    unfold v
    rw [map_sum]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft γ)
    intro σ
    change γ (if ρ σ = x then B σ else 0) = if ρ (γ * σ) = ρ γ * x then B (γ * σ) else 0
    simp only [map_mul, mul_right_inj, apply_ite γ, map_zero]
    split
    · change γ (IsGalois.normalBasis K L σ) = IsGalois.normalBasis K L (γ * σ)
      rw [IsGalois.normalBasis_apply σ, IsGalois.normalBasis_apply (γ * σ)]
      rfl
    · rfl
  · intro u he
    have coeff (x : F) : B.repr (v x) 1 = if 1 = x then 1 else 0 := by
      unfold v
      change (B.coord 1) _ = _
      rw [map_sum]
      rw [Finset.sum_eq_single (1 : L ≃ₐ[K] L)]
      · simp [Module.Basis.coord_apply, apply_ite]
      · intro σ _ hs
        split <;> simp [Module.Basis.coord_apply, Ne.symm hs]
      · simp
    by_contra hn
    have := congrArg (fun z => B.repr z 1) he
    simp [coeff, Ne.symm hn] at this

theorem absolute_regular_frame_strong {K F : Type} [Field K] [CharZero K] [Group F]
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* F)
    (ho : IsOpen (ρ.ker : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))) :
    ∃ v : F → AlgebraicClosure K, (∀ γ x, v (ρ γ * x) = γ (v x)) ∧
      ∀ u : F, v u = v 1 → u = 1 := by
  classical
  let C : ClosedSubgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
    ⟨ρ.ker,ρ.ker.isClosed_of_isOpen ho⟩
  let E := IntermediateField.fixedField ρ.ker
  have eq : E.fixingSubgroup = ρ.ker := InfiniteGalois.fixingSubgroup_fixedField C
  have fd : FiniteDimensional K E := (InfiniteGalois.isOpen_iff_finite E).mp (eq.symm ▸ ho)
  have gal : IsGalois K E := (InfiniteGalois.normal_iff_isGalois E).mp (by rw [eq]; infer_instance)
  let π : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* (E ≃ₐ[K] E) :=
    AlgEquiv.restrictNormalHom E
  have sur : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)
  have le : π.ker ≤ ρ.ker := by
    intro σ h
    rw [← eq,IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have hs : π σ = 1 := h
    have hh : ((π σ ⟨x,hx⟩ : E) : AlgebraicClosure K) = σ x :=
      AlgEquiv.restrictNormal_apply E σ ⟨x,hx⟩
    rw [hs] at hh
    exact hh.symm
  let τ := MonoidHom.liftOfSurjective π sur ⟨ρ,le⟩
  have comp : τ.comp π = ρ :=
    congrArg Subtype.val ((MonoidHom.liftOfSurjective π sur).symm_apply_apply ⟨ρ,le⟩)
  obtain ⟨v,hv,inj⟩ := regular_frame_at_one τ
  refine ⟨fun x => (v x).val,?_,fun u hu => inj u (Subtype.ext hu)⟩
  intro γ x
  have h : ρ γ = τ (π γ) := (DFunLike.congr_fun comp γ).symm
  change (v (ρ γ * x)).val = γ (v x).val
  rw [h,hv]
  exact AlgEquiv.restrictNormal_apply E γ (v x)

theorem absolute_regular_frame {K F : Type} [Field K] [CharZero K] [Group F]
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* F)
    (ho : IsOpen (ρ.ker : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))) :
    ∃ v : F → AlgebraicClosure K, (∀ γ x, v (ρ γ * x) = γ (v x)) ∧
      ∀ u : F, (∀ x, v (x * u) = v x) → u = 1 := by
  obtain ⟨v,hv,inj⟩ := absolute_regular_frame_strong ρ ho
  exact ⟨v,hv,fun u h => inj u (by simpa using h 1)⟩
end Q473Plus




