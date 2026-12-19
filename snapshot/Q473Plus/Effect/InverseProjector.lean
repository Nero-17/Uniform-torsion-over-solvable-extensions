import Q473Plus.Effect.MatrixInnerInverse
namespace Q473Plus.Effect.Payload
open Matrix
variable {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Module.Invertible R M] {n k : ℕ}

theorem inverse_projector (B : Matrix (Fin n) (Fin k) R) (X : Matrix (Fin k) (Fin n) R)
    (ok : B * X * B = B) (q : (Fin n → R) →ₗ[R] M) (surj : Function.Surjective q)
    (rel : LinearMap.range B.mulVecLin = LinearMap.ker q) :
    LineProjector (1 - B * X) ∧
    Nonempty (M ≃ₗ[R] LinearMap.range (1 - B * X).mulVecLin) := by
  let P := 1 - B * X
  have zero : LinearMap.ker q ≤ LinearMap.ker P.mulVecLin := by
    rw [← rel]
    rintro _ ⟨x,rfl⟩
    change P.mulVec (B.mulVec x) = 0
    rw [Matrix.mulVec_mulVec,show P * B = 0 by rw [show P = 1 - B * X from rfl,Matrix.sub_mul,Matrix.one_mul,ok,sub_self],
      Matrix.zero_mulVec]
  obtain ⟨s₀,hs₀⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  let t := P.mulVecLin.comp s₀
  have val (x) : t (q x) = P.mulVec x := by
    have h : s₀ (q x) - x ∈ LinearMap.ker q := by
      rw [LinearMap.mem_ker,map_sub,show q (s₀ (q x)) = q x from LinearMap.congr_fun hs₀ _,sub_self]
    have z := LinearMap.mem_ker.mp (zero h)
    rw [map_sub,sub_eq_zero] at z
    exact z
  have sec (x) : q (t x) = x := by
    obtain ⟨x,rfl⟩ := surj x
    have h : q (B.mulVec (X.mulVec x)) = 0 := LinearMap.mem_ker.mp
      (rel ▸ (show B.mulVec (X.mulVec x) ∈ LinearMap.range B.mulVecLin from ⟨_,rfl⟩))
    rw [val,show P = 1 - B * X from rfl,Matrix.sub_mulVec,Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec,map_sub,h,sub_zero]
  let s := fun i => q (Pi.single i 1)
  let f := fun i => (LinearMap.proj i).comp t
  have recon (x : M) : ∑ i, f i x • s i = x := by
    simp only [s,← map_smul,← map_sum]
    have a : ∑ i, f i x • Pi.single i (1 : R) = t x := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply,f]
    rw [a,sec]
  have eq : lineMatrix s f = P := by
    ext i j
    change t (q (Pi.single j 1)) i = P i j
    rw [val]
    simp [Matrix.mulVec,dotProduct,Pi.single_apply]
  change LineProjector P ∧ Nonempty (M ≃ₗ[R] LinearMap.range P.mulVecLin)
  rw [← eq]
  refine ⟨dual_frame_projector s f ?_ recon line_swap,?_⟩
  · intro a ha
    apply (Module.Invertible.toModuleEnd_bijective R M).injective
    exact LinearMap.ext (fun x => (ha x).trans (zero_smul R x).symm)
  · obtain ⟨inj,rng⟩ := line_range s f recon
    rw [← rng]
    exact ⟨LinearEquiv.ofInjective _ inj⟩
end Q473Plus.Effect.Payload
