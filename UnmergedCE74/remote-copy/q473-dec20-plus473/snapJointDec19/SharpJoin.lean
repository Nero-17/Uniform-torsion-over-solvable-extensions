import Lift
import Units

namespace Q473.CE74

theorem no_line_of_lifted_units {R K k : Type*} [CommRing R] [Field K] [Field k]
    {m : ℕ} (hm : 2 ≤ m) (f : R →+* K) (hf : Function.Injective f)
    (ρ : R →+* k) (t : R) (ht : f t ≠ 0)
    (v : Fin m → R) (s : Fin m) (hs : IsUnit (v s))
    (w : Fin m → Fin m → Fin m → R)
    (red : ∀ i j l, ρ (w i j l) = if l = i then ρ (v j) else 0) :
    ¬ ∀ i j, ∃ a : K, ∀ l, f (v l + t * w i j l) = a * f (v l) := by
  intro lines
  apply no_common_matrix_unit_line hm (fun l => ρ (v l))
  · intro hz
    exact (hs.map ρ).ne_zero (congrFun hz s)
  intro i j
  obtain ⟨a, ha⟩ := lines i j
  have h : ∃ b : K, ∀ l, f (w i j l) = b * f (v l) := by
    refine ⟨(a - 1) / f t, fun l => ?_⟩
    have e := ha l
    rw [map_add, map_mul] at e
    rw [div_mul_eq_mul_div, eq_div_iff ht]
    linear_combination e
  obtain ⟨_, b, hb⟩ := Q473.primitive_line_reduction f hf ρ v (w i j) s hs h
  exact ⟨b, funext fun l => (red i j l).symm.trans (hb l)⟩

end Q473.CE74
