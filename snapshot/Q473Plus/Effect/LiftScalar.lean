import Q473Plus.Effect.FiniteEigen
namespace Q473Plus.Effect.Payload
open Matrix
variable {K I X : Type} [Field K] [Fintype I] [DecidableEq I] [TopologicalSpace X]
    {S : Set X} (v : X → I → K)

/-- Homogeneous representatives need not vary continuously. Only the inverse images
of hyperplanes are required to be closed. -/
theorem fixed_scalar (irr : IsIrreducible S) (nz : ∀ x ∈ S, v x ≠ 0)
    (span : Submodule.span K (v '' S) = ⊤)
    (closed : ∀ f : (I → K) →ₗ[K] K, IsClosed {x | f (v x) = 0})
    (T : Matrix I I K) (fix : ∀ x ∈ S, ∃ c : K, T *ᵥ v x = c • v x) :
    ∃ c : K, T = c • (1 : Matrix I I K) := by
  classical
  let Z := fun c : K => {x | T *ᵥ v x = c • v x}
  have cl (c : K) : IsClosed (Z c) := by
    let A : Module.End K (I → K) := Matrix.toLin' T - c • LinearMap.id
    have eq : Z c = ⋂ i : I, {x | ((LinearMap.proj i).comp A) (v x) = 0} := by
      ext x
      simp only [Z,Set.mem_ofPred_eq,Set.mem_iInter,LinearMap.comp_apply,
        LinearMap.proj_apply,A,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
        Matrix.toLin'_apply,Pi.sub_apply,sub_eq_zero]
      exact funext_iff
    rw [eq]
    exact isClosed_iInter fun i => closed _
  let U := (finite_eigen (Matrix.toLin' T)).toFinset
  have cover : S ⊆ ⋃₀ ↑(U.image Z) := by
    intro x hx
    obtain ⟨c,hc⟩ := fix x hx
    have mem : c ∈ U := by
      simp only [U,Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
      exact ⟨v x,nz x hx,hc⟩
    exact Set.mem_sUnion.mpr ⟨Z c,Finset.mem_image.mpr ⟨c,mem,rfl⟩,hc⟩
  obtain ⟨W,hw,sub⟩ := isIrreducible_iff_sUnion_isClosed.mp irr (U.image Z) (by
    intro W hw
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hw
    exact cl c) cover
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hw
  refine ⟨c,Matrix.toLin'.injective (LinearMap.ext_on span ?_)⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [Matrix.toLin'_apply,Matrix.toLin'_apply,Matrix.smul_mulVec,Matrix.one_mulVec]
  exact sub hx

theorem lift_unique_scalar (irr : IsIrreducible S) (nz : ∀ x ∈ S, v x ≠ 0)
    (span : Submodule.span K (v '' S) = ⊤)
    (closed : ∀ f : (I → K) →ₗ[K] K, IsClosed {x | f (v x) = 0})
    (A B : (Matrix I I K)ˣ)
    (same : ∀ x ∈ S, ∃ c : K, A.val *ᵥ v x = c • B.val *ᵥ v x) :
    ∃ c : K, c ≠ 0 ∧ A.val = c • B.val := by
  obtain ⟨c,hc⟩ := fixed_scalar v irr nz span closed ((B⁻¹).val * A.val) (by
    intro x hx
    obtain ⟨d,hd⟩ := same x hx
    refine ⟨d,?_⟩
    rw [← Matrix.mulVec_mulVec,hd,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
      Units.inv_mul,Matrix.one_mulVec])
  have eq : A.val = c • B.val := by
    have h := congrArg (fun M => B.val * M) hc
    simpa only [← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul,Matrix.mul_smul,
      Matrix.mul_one] using h
  refine ⟨c,?_,eq⟩
  intro h
  obtain ⟨x,hx⟩ := irr.nonempty
  apply nz x hx
  rw [← Matrix.one_mulVec (v x),← Units.inv_mul A,← Matrix.mulVec_mulVec,eq,h,
    zero_smul,Matrix.zero_mulVec,Matrix.mulVec_zero]
end Q473Plus.Effect.Payload
