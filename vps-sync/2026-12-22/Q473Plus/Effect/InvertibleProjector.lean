import Q473Plus.Effect.LineCoordinates
namespace Q473Plus.Effect.Payload
open Module TensorProduct
variable {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Module.Invertible R M]

theorem line_swap (g : M →ₗ[R] R) (x y : M) : g x • y = g y • x := by
  by_cases hy : y = 0
  · simp [hy]
  obtain ⟨a,ha⟩ := (Module.Invertible.toModuleEnd_bijective R M).surjective (g.smulRight y)
  have eval (z : M) : a • z = g z • y := DFunLike.congr_fun ha z
  have eq : a = g y := by
    have h : (a - g y) • y = 0 := by rw [sub_smul,eval y,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hy)
  exact (eval x).symm.trans (by rw [eq])

theorem line_projector_exists (R M : Type) [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.Invertible R M] :
    ∃ (n : ℕ) (s : Fin n → M) (f : Fin n → M →ₗ[R] R),
      LineProjector (lineMatrix s f) ∧ (∀ x, ∑ i, f i x • s i = x) ∧
      Function.Injective (lineCoordinates f) ∧
      LinearMap.range (lineCoordinates f) = LinearMap.range (lineMatrix s f).mulVecLin := by
  classical
  let e := Module.Invertible.linearEquiv R M
  obtain ⟨S,hS⟩ := TensorProduct.exists_finset (e.symm 1)
  let b := (Fintype.equivFin (↥S)).symm
  let s := fun i => (b i).val.2
  let f := fun i => (b i).val.1
  have tr : ∑ i, f i (s i) = 1 := by
    rw [e.symm_apply_eq,map_sum,← Finset.sum_coe_sort,eq_comm] at hS
    exact (Equiv.sum_comp b (fun a => e (a.val.1 ⊗ₜ[R] a.val.2))).trans hS
  have recon (x : M) : ∑ i, f i x • s i = x := by
    simp_rw [fun i => line_swap (f i) x (s i)]
    rw [← Finset.sum_smul,tr,one_smul]
  refine ⟨_,s,f,dual_frame_projector s f ?_ recon line_swap,recon,line_range s f recon⟩
  intro a ha
  apply (Module.Invertible.toModuleEnd_bijective R M).injective
  exact LinearMap.ext (fun x => (ha x).trans (zero_smul R x).symm)
end Q473Plus.Effect.Payload
