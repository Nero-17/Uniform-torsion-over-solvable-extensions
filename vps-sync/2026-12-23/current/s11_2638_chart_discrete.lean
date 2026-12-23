import Mathlib

namespace Q473.Chart2638

variable {𝕜 E P : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [TopologicalSpace P] [ChartedSpace E P]

theorem singleton_open (h : Module.finrank 𝕜 E = 0) (x : P) :
    IsOpen ({x} : Set P) := by
  haveI : Subsingleton E := Module.finrank_zero_iff.mp h
  have hx : x ∈ (chartAt E x).source := mem_chart_source E x
  have hs : (chartAt E x).source = ({x} : Set P) := by
    ext y
    constructor
    · intro hy
      exact Set.mem_singleton_iff.mpr
        ((chartAt E x).injOn hy hx (Subsingleton.elim _ _))
    · intro hy
      rw [Set.mem_singleton_iff.mp hy]
      exact hx
  rw [← hs]
  exact (chartAt E x).open_source

theorem discrete_of_finrank_zero (h : Module.finrank 𝕜 E = 0) :
    DiscreteTopology P :=
  discreteTopology_iff_isOpen_singleton.mpr (fun x => singleton_open h x)

end Q473.Chart2638
