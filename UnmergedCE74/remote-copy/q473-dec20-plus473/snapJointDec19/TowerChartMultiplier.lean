import TowerResidueTrim

namespace Q473Plus.Cad

theorem tower_chart_multiplier {k K P : Type} [Field k] [Field K] [Algebra k K]
    (R : Subalgebra k K) (a b : P → R) (d u : K) (hd : d ≠ 0)
    (h : ∀ z, (a z : K) * d = (b z : K) * u) (hr : u / d ∈ R) :
    ∃ c : R, ∀ z, a z = b z * c := by
  refine ⟨⟨u / d, hr⟩, fun z => Subtype.ext ?_⟩
  change (a z : K) = (b z : K) * (u / d)
  rw [← mul_div_assoc, eq_div_iff hd]
  exact h z

end Q473Plus.Cad
