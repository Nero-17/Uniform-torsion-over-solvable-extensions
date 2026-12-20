import ExactJoinLie19Generic

namespace Q473Plus.Lie.Grid
open Q473Plus.Lie.Greenberg MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem generic_of_localized (F : Finset (MvPolynomial σ ℤ))
    (G : List (MvPolynomial σ ℤ)) (cols : List σ) (sub : ∀ a ∈ G, a ∈ F)
    (P : Ideal (MvPolynomial σ ℚ)) [hp : P.IsPrime]
    (he : rational (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) F = P)
    (hJ : algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ) (minorValue G cols) ∉ P)
    (h : P.map (algebraMap _ (Localization.AtPrime P)) ≤
      (rational (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) G.toFinset).map
        (algebraMap _ (Localization.AtPrime P))) : GenericMinor F := by
  unfold GenericMinor
  rw [he]
  refine ⟨G,cols,sub,hJ,?_⟩
  intro a ha
  let f := algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)
  have hfa : f a ∈ P := by
    rw [← he]
    exact Ideal.subset_span ⟨a,ha,rfl⟩
  have hm : algebraMap _ (Localization.AtPrime P) (f a) ∈
      (rational f G.toFinset).map (algebraMap _ (Localization.AtPrime P)) :=
    h (Ideal.mem_map_of_mem _ hfa)
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff
    P.primeCompl (Localization.AtPrime P)] at hm
  obtain ⟨b,hb,hba⟩ := hm
  refine chart_clear_multiplier ((Submonoid.pos ℤ).map (C (σ := σ))) G.toFinset ?_
    P hp a b hb hba
  rintro _ ⟨t,ht,rfl⟩
  change 0 < t at ht
  refine ⟨t.toNat,by omega,?_⟩
  rw [← map_natCast (C (σ := σ) : ℤ →+* MvPolynomial σ ℤ),Int.toNat_of_nonneg ht.le]

end Q473Plus.Lie.Grid
