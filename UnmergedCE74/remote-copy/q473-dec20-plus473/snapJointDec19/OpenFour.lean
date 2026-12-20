import Q473Plus.Surface.ActualPeriod

namespace Q473Plus.Surface
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge
open Q473Plus.Exact Matrix Filter Topology

variable {K : Type} [Field K] [NumberField K]

theorem open_four_of_nhds_one {p : ℕ} [Fact p.Prime] {A : AbelianVariety K}
    (C : LayerCoordinates p (Fin 4) A.Points)
    (h : {g : standardFour ℤ_[p] | g.val ∈ (LayerCoordinates.representation (Gal K) C).range}
      ∈ 𝓝 (1 : standardFour ℤ_[p])) :
    IsOpen {g : standardFour ℤ_[p] | g.val ∈ (LayerCoordinates.representation (Gal K) C).range} := by
  change IsOpen (((LayerCoordinates.representation (Gal K) C).range.comap
    (standardFour ℤ_[p]).subtype) : Set (standardFour ℤ_[p]))
  apply Subgroup.isOpen_of_mem_nhds _ (g := (1 : standardFour ℤ_[p]))
  exact h

end Q473Plus.Surface

