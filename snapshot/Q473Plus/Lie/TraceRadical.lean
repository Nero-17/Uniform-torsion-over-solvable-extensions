import Q473Plus.Lie.FrameIndex
namespace Q473Plus.Lie.Nearby
open Matrix
theorem trace_split {F I N : Type} [Field F] [CharZero F] [IsAlgClosed F]
    [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N]
    (e : I → Matrix N N ℤ) (M : Matrix I I ℤ) (hm : M.det ≠ 0)
    (hg : ∀ i j, M i j = (e i * e j).trace)
    (E : Subalgebra F (Matrix N N F))
    (he : ∀ t, (Int.castRingHom F).mapMatrix (e t) ∈ E)
    (hspan : ∀ a ∈ E, ∃ c : I → F, a = ∑ t, c t • (Int.castRingHom F).mapMatrix (e t)) :
    ∃ (n : ℕ) (s : Fin n → ℕ), (∀ j, NeZero (s j)) ∧
      Nonempty (I ≃ (Σ j, Fin (s j) × Fin (s j))) ∧ Nonempty (E ≃ₐ[F] Components s F) := by
  have art : IsArtinianRing E := IsArtinianRing.of_finite F E
  have sem : IsSemisimpleRing E := by
    apply IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr
    apply eq_bot_iff.mpr
    intro a ha
    obtain ⟨c,hc⟩ := hspan a a.property
    obtain ⟨m,hmr⟩ := IsArtinianRing.isNilpotent_jacobson E
    have van (i : I) : Matrix.trace ((Int.castRingHom F).mapMatrix (e i) * a.val) = 0 := by
      let t : E := ⟨(Int.castRingHom F).mapMatrix (e i), he i⟩
      have nil : IsNilpotent (t * a) := by
        refine ⟨m,?_⟩
        have hz := Ideal.pow_mem_pow ((Ring.jacobson E).mul_mem_left t ha) m
        rw [hmr] at hz
        exact hz
      exact isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent (nil.map E.val))
    have hu : IsUnit ((Int.castRingHom F).mapMatrix M).det := by
      rw [← RingHom.map_det,isUnit_iff_ne_zero]
      change (M.det : F) ≠ 0
      exact_mod_cast hm
    have cz : c = 0 := by
      apply Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
      rw [Matrix.mulVec_zero]
      ext i
      have h := van i
      rw [hc] at h
      simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,
        ← map_mul] at h
      rw [Matrix.mulVec, dotProduct,Pi.zero_apply]
      refine Eq.trans (Finset.sum_congr rfl ?_) h
      intro j _
      change (M i j : F) * c j = _
      rw [hg,mul_comm]
      simp only [Matrix.trace,Matrix.diag_apply,Int.cast_sum]
      rfl
    change a = 0
    apply Subtype.ext
    simpa [cz] using hc
  obtain ⟨n,s,hn,⟨f⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed F E
  exact ⟨n,s,hn,frame_index e M hm hg E f he hspan,⟨f⟩⟩
end Q473Plus.Lie.Nearby
