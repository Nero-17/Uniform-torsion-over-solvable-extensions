import CadOrbitAvoid25

namespace Q473Plus.Cad
open MvPolynomial

-- CE74 2989: take the product over all left relabellings of the separating polynomial.
theorem regularFree_orbit_product25 {G K L : Type} [Group G] [_root_.Finite G]
    [Field K] [Infinite K] [Field L] [Algebra K L]
    (v : G → L) (hv : regularFree25 v) :
    ∃ P : MvPolynomial G K, (∀ a : G, rename (fun j : G => a * j) P = P) ∧
      (PrimeSpectrum.basicOpen P : Set (PrimeSpectrum (MvPolynomial G K))) ⊆
        regularFreeSpec25 G K ∧ aeval v P ≠ 0 := by
  classical
  letI := Fintype.ofFinite G
  obtain ⟨d, sub, hd⟩ := regularFree_orbit_avoid25 (K := K) v hv
  let shift : G → (MvPolynomial G K →ₐ[K] MvPolynomial G K) :=
    fun a => rename (fun j : G => a * j)
  refine ⟨∏ a : G, shift a d, ?_, ?_, ?_⟩
  · intro b
    rw [map_prod]
    trans ∏ a : G, shift (b * a) d
    · apply Finset.prod_congr rfl
      intro a _
      have h : (shift b).comp (shift a) = shift (b * a) := by
        apply MvPolynomial.algHom_ext
        intro j
        simp [shift, mul_assoc]
      exact DFunLike.congr_fun h d
    · exact Fintype.prod_equiv (Equiv.mulLeft b)
        (fun a : G => shift (b * a) d) (fun a : G => shift a d) (fun _ => rfl)
  · intro x hx
    apply sub
    intro hmem
    have hone : shift 1 = AlgHom.id K (MvPolynomial G K) := by
      ext j
      simp [shift]
    have hdiv := Finset.dvd_prod_of_mem (fun a : G => shift a d) (Finset.mem_univ (1 : G))
    rw [hone] at hdiv
    obtain ⟨q, hq⟩ := hdiv
    apply hx
    rw [hq]
    exact x.asIdeal.mul_mem_right q hmem
  · rw [map_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro a _
    have h : (aeval v : MvPolynomial G K →ₐ[K] L).comp (shift a) =
        aeval (fun j => v (a * j)) := by
      ext j
      simp [shift]
    exact (DFunLike.congr_fun h d).trans_ne (hd a)

end Q473Plus.Cad
