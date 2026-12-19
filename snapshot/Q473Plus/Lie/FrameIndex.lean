import Q473Plus.Lie.PullFrame
namespace Q473Plus.Lie.Nearby
open Matrix
theorem frame_index {F I J N : Type} [Field F] [CharZero F]
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    [Fintype N] [DecidableEq N] {s : J → ℕ}
    (e : I → Matrix N N ℤ) (M : Matrix I I ℤ) (hm : M.det ≠ 0)
    (hg : ∀ i j, M i j = (e i * e j).trace)
    (E : Subalgebra F (Matrix N N F)) (f : E ≃ₐ[F] Components s F)
    (he : ∀ t, (Int.castRingHom F).mapMatrix (e t) ∈ E)
    (hspan : ∀ a ∈ E, ∃ c : I → F, a = ∑ t, c t • (Int.castRingHom F).mapMatrix (e t)) :
    Nonempty (I ≃ (Σ j, Fin (s j) × Fin (s j))) := by
  let x : I → E := fun t => ⟨(Int.castRingHom F).mapMatrix (e t),he t⟩
  let A : (I → F) →ₗ[F] E := {
    toFun := fun c => ∑ t, c t • x t
    map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }
  have surj : Function.Surjective A := by
    intro a
    obtain ⟨c,hc⟩ := hspan a a.property
    refine ⟨c,Subtype.ext ?_⟩
    simpa [A,x] using hc.symm
  have hu : IsUnit ((Int.castRingHom F).mapMatrix M).det := by
    rw [← RingHom.map_det,isUnit_iff_ne_zero]
    change (M.det : F) ≠ 0
    exact_mod_cast hm
  have inj : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    intro c hc
    have zero : ∑ t, c t • (Int.castRingHom F).mapMatrix (e t) = 0 := by
      simpa [A,x] using congrArg (fun a : E => a.val) hc
    apply Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
    rw [Matrix.mulVec_zero]
    ext i
    have h := congrArg (fun a => Matrix.trace ((Int.castRingHom F).mapMatrix (e i) * a)) zero
    simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,
      Matrix.mul_zero,Matrix.trace_zero,← map_mul] at h
    rw [Matrix.mulVec, dotProduct,Pi.zero_apply]
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro j _
    change (M i j : F) * c j = _
    rw [hg,mul_comm]
    simp only [Matrix.trace,Matrix.diag_apply,Int.cast_sum]
    rfl
  have eq := ((LinearEquiv.ofBijective A ⟨inj,surj⟩).trans f.toLinearEquiv).finrank_eq
  apply Fintype.card_eq.mp
  simpa [Components,Module.finrank_pi,Module.finrank_pi_fintype,Module.finrank_matrix,Fintype.card_sigma] using eq
end Q473Plus.Lie.Nearby
