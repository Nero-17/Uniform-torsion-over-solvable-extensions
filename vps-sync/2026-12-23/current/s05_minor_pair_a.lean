import Mathlib

namespace Q473.Minor1440A

/-- Reduced data. Saturation makes the inclusion injective, and the
primitive quotient class survives under the reduced quotient map. -/
theorem columns {K U V W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {i : ℕ}
    (b : Module.Basis (Fin (2*i)) K (U × U))
    (j : U →ₗ[K] V) (hj : Function.Injective j)
    (q : V →ₗ[K] W) (hq : ∀ u, q (j u) = 0)
    (z : V) (hz : q z ≠ 0) (one : U)
    (Z : (U × U) →ₗ[K] (V × V)) (hZ : Z (0, one) = (z, 0)) :
    ∃ c : Fin (2*i+1) → V × V, LinearIndependent K c ∧
      c 0 = (z, 0) ∧ (∀ t : Fin (2*i), c t.succ = (j (b t).1, j (b t).2)) ∧
      ∀ t, ∃ x y : U × U, (j y.1, j y.2) - Z x = c t := by
  let J : (U × U) →ₗ[K] (V × V) := j.prodMap j
  have hinj : Function.Injective J := by
    intro x y h
    exact Prod.ext (hj (congrArg Prod.fst h)) (hj (congrArg Prod.snd h))
  let c : Fin (2*i+1) → V × V := Fin.cons (z, 0) (fun t => J (b t))
  have hc : ∀ t : Fin (2*i), c t.succ = J (b t) := by simp [c]
  refine ⟨c, ?_, by simp [c], hc, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fin.sum_univ_succ] at ha
    simp only [hc, show c 0 = (z, 0) by simp [c]] at ha
    let Q : (V × V) →ₗ[K] W := q.comp (LinearMap.fst K V V)
    have hvan : ∀ u, Q (J u) = 0 := fun u => hq u.1
    have h := congrArg Q ha
    simp only [map_add, map_sum, map_smul, hvan, smul_zero, Finset.sum_const_zero,
      add_zero, map_zero] at h
    have h0 : a 0 = 0 := (smul_eq_zero.mp h).resolve_right hz
    rw [h0, zero_smul, zero_add] at ha
    have htail : ∑ t : Fin (2*i), a t.succ • b t = 0 := by
      apply hinj
      rw [map_sum, map_zero]
      simpa only [map_smul] using ha
    have ht := (Fintype.linearIndependent_iff.mp b.linearIndependent)
      (fun t => a t.succ) htail
    intro t
    exact Fin.cases h0 ht t
  · intro t
    refine Fin.cases ?_ (fun u => ?_) t
    · refine ⟨-(0, one), 0, ?_⟩
      rw [map_neg, hZ]
      change (j 0, j 0) - -(z, (0 : V)) = c 0
      rw [map_zero, show ((0 : V), (0 : V)) = (0 : V × V) from rfl, zero_sub, neg_neg]
      simp [c]
    · exact ⟨0, b u, by rw [map_zero, sub_zero, hc]; rfl⟩

end Q473.Minor1440A
