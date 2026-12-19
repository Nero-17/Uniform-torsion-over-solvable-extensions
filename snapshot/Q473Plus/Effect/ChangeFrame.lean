import Q473Plus.Effect.PointExtension
namespace Q473Plus.Effect
open Height
variable {K S J L I : Type} [Field K] [Field S] [Algebra K S] [Field L] [Algebra K L]
    (A : J → Subalgebra K S) (h t : J → Sˣ)

theorem section_value_generic (d) (s) (hs : s ∈ tupleSpace A h t d) (i : J) :
    ((s.2 i : A i) : S) = s.1 * chartFactor h t d i := by
  obtain ⟨v,rfl⟩ := hs
  rfl

theorem value_minor (d) (s r) (hs : s ∈ tupleSpace A h t d) (hr : r ∈ tupleSpace A h t d)
    (i j : J) (R : Subalgebra K S) (hi : A i ≤ R) (hj : A j ≤ R) (v : R →ₐ[K] L) :
    v (Subalgebra.inclusion hi (s.2 i)) * v (Subalgebra.inclusion hj (r.2 j)) =
    v (Subalgebra.inclusion hi (r.2 i)) * v (Subalgebra.inclusion hj (s.2 j)) := by
  rw [← map_mul,← map_mul]
  apply congrArg v
  apply Subtype.ext
  change (s.2 i : S) * (r.2 j : S) = (r.2 i : S) * (s.2 j : S)
  rw [section_value_generic A h t _ s hs,section_value_generic A h t _ s hs,
    section_value_generic A h t _ r hr,section_value_generic A h t _ r hr]
  ring

theorem frame_height [NumberField K] [Finite I] (u v : I → K)
    (hu : u ≠ 0) (hv : v ≠ 0) (minor : ∀ i j, u i * v j = u j * v i) :
    logHeight u = logHeight v := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  have e : u = (u j / v j) • v := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [div_mul_eq_mul_div,← minor,mul_div_cancel_right₀ _ hj]
  have c : u j / v j ≠ 0 := fun bad => hu (by rw [e,bad,zero_smul])
  exact (congrArg logHeight e).trans (logHeight_smul_eq_logHeight _ c)

theorem common_height [NumberField K] [Finite I] (d) (s : I → S × (∀ j, A j))
    (hs : ∀ k, s k ∈ tupleSpace A h t d) (i j : J) (R : Subalgebra K S)
    (hi : A i ≤ R) (hj : A j ≤ R) (v : R →ₐ[K] K)
    (ni : (fun k => v (Subalgebra.inclusion hi ((s k).2 i))) ≠ 0)
    (nj : (fun k => v (Subalgebra.inclusion hj ((s k).2 j))) ≠ 0) :
    logHeight (fun k => v (Subalgebra.inclusion hi ((s k).2 i))) =
    logHeight (fun k => v (Subalgebra.inclusion hj ((s k).2 j))) :=
  frame_height _ _ ni nj (fun k l => value_minor A h t d _ _ (hs k) (hs l) i j R hi hj v)
end Q473Plus.Effect
