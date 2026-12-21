import WhiteLift

namespace Q473.CE74
open Polynomial

/-- A single algebraic root gives one specialization of the whole quotient,
including the inverse of the selected coordinate and the splitting matrices. -/
theorem whiteRoot_specialization {A K : Type*} [CommRing A] [Field K]
    (σ : A →+* K) (p : Polynomial A) (hm : p.Monic) (hd : 0 < p.natDegree) :
    ∃ r : AlgebraicClosure K, IsIntegral K r ∧
      ∃ φ : AdjoinRoot p →+* AlgebraicClosure K,
        φ (AdjoinRoot.root p) = r ∧
        ∀ a : A, φ (AdjoinRoot.of p a) = algebraMap K (AlgebraicClosure K) (σ a) := by
  let j := algebraMap K (AlgebraicClosure K)
  have hn : (p.map (j.comp σ)).natDegree ≠ 0 := by
    rw [hm.natDegree_map]
    exact hd.ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map (j.comp σ)) hn
  have he : p.eval₂ (j.comp σ) r = 0 := by
    rw [← Polynomial.eval_map]
    exact hr
  refine ⟨r, Algebra.IsIntegral.isIntegral r, AdjoinRoot.lift (j.comp σ) r he, ?_, ?_⟩
  · simp
  · intro a
    simp [j]

end Q473.CE74
