import Q473Plus.Effect.PolynomialUnit
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {A J : Type} [CommRing A]

theorem totalDegree_open (F : MvPolynomial J A) (hF : F ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ {k : Type} [Field k] (φ : A →+* k), φ a ≠ 0 →
      (MvPolynomial.map φ F).totalDegree = F.totalDegree := by
  classical
  have hn : F.support.Nonempty := by
    by_contra h
    apply hF
    ext s
    change F.coeff s = 0
    exact not_ne_iff.mp fun hs => h ⟨s,mem_support_iff.mpr hs⟩
  obtain ⟨s,hs,he⟩ := Finset.exists_mem_eq_sup F.support hn (fun m => m.sum fun _ e => e)
  refine ⟨F.coeff s,mem_support_iff.mp hs,?_⟩
  intro k _ φ ha
  apply le_antisymm
  · apply Finset.sup_le
    intro m hm
    apply le_totalDegree
    rw [mem_support_iff]
    rw [mem_support_iff,coeff_map] at hm
    exact fun h => hm (by rw [h,map_zero])
  · have hs' : s ∈ (MvPolynomial.map φ F).support := by
      rw [mem_support_iff,coeff_map]
      exact ha
    exact le_trans (le_of_eq he) (le_totalDegree hs')

theorem totalDegree_fraction [IsDomain A] (K : Type) [Field K] [Algebra A K]
    [IsFractionRing A K] (F : MvPolynomial J A) :
    (MvPolynomial.map (algebraMap A K) F).totalDegree = F.totalDegree := by
  by_cases h : F = 0
  · simp [h]
  obtain ⟨a,ha,spec⟩ := totalDegree_open F h
  exact spec (algebraMap A K) (fun h => ha (IsFractionRing.injective A K (h.trans (map_zero _).symm)))
end Q473Plus.Effect.Atlas.Query
