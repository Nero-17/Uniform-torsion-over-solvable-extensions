import SearchStage
import A1010

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem Stage.search_children_bound (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    (bound : Option (Fin n) → ℕ)
    (children : ∀ i k, (s.branch h i).val.family.occurs k → k ≤ bound i)
    (m : ℕ) (hm : a.family.occurs m) :
    m ≤ Finset.univ.sup bound := by
  classical
  by_contra! large
  have exceptional : (s.branch h none).val.family.occurs m := by
    refine projection_exceptional_sample (fun y => (s.labels h y).family)
      none (some none) (stageFibres n) s.V rfl ?_ ?_
      (Finset.univ.sup bound) m ?_ large hm
    · intro i hi
      rw [List.getElem?_eq_getElem hi]
      simp only [stageFibres, List.getElem_ofFn, Option.getD_some]
      rfl
    · rw [show (stageFibres n).length = n by simp [stageFibres]]
      exact avoid
    · intro i hi k hk
      rw [List.getElem?_eq_getElem hi] at hk
      simp only [stageFibres, List.getElem_ofFn, Option.getD_some] at hk
      have lt : i < n := by simpa [stageFibres] using hi
      exact (children (some ⟨i, lt⟩) k hk).trans
        (Finset.le_sup (f := bound) (Finset.mem_univ _))
  exact (Nat.not_le_of_lt large) ((children none m exceptional).trans
    (Finset.le_sup (f := bound) (Finset.mem_univ _)))

#print axioms Stage.search_children_bound
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
