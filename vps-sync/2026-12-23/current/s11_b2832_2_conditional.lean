import Mathlib

open IntermediateField

theorem independent_ratios_2832
    {k E K ι : Type*} [Field k] [Field E] [Field K] [Algebra k E] [Algebra k K]
    [Finite ι] (a : ι → E) (d : E) (hd : d ≠ 0) (φ : E →ₐ[k] K) (n : ℕ)
    (hgen : IntermediateField.adjoin k (Set.range fun i => a i / d) = ⊤)
    (hn : Algebra.trdeg k E = n) :
    φ d ≠ 0 ∧ ∃ j : Fin n → ι,
      AlgebraicIndependent k (fun i => φ (a (j i)) / φ d) := by
  classical
  refine ⟨fun h => hd (φ.injective (h.trans (map_zero φ).symm)), ?_⟩
  let r : ι → E := fun i => a i / d
  have hg : IntermediateField.adjoin k (Set.range r) = ⊤ := hgen
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range r)) E := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hg, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, hsub, ht⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range r)
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.mp (ht.cardinalMk_eq_trdeg.trans hn)
  have hpre : ∀ i : Fin n, ∃ j, r j = (e.symm i : E) := fun i => hsub (e.symm i).property
  choose j hj using hpre
  refine ⟨j, ?_⟩
  have heq : (fun i => φ (a (j i)) / φ d) = φ ∘ ((Subtype.val : t → E) ∘ e.symm) := by
    funext i
    change φ (a (j i)) / φ d = φ (e.symm i : E)
    rw [← hj i]
    exact (map_div₀ φ (a (j i)) d).symm
  rw [heq]
  exact (ht.1.comp e.symm e.symm.injective).map' φ.injective
