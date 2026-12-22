import Q473Plus.OriginalBridge
import Q473.Main.Uniformisation
import Q473Plus.WordSimple

namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height
variable {g d : ℕ}

theorem rigidity_all_dimensions (analytic : GeometricUniformisation)
    (positive : 0 < g → 0 < d → FilteredFiniteness g d) :
    FilteredFiniteness g d := by
  classical
  by_cases inhabited : Nonempty (Member g d)
  swap
  · exact ⟨∅, Set.finite_empty, fun i => (inhabited ⟨i⟩).elim⟩
  obtain ⟨j⟩ := inhabited
  by_cases hg : 0 < g
  · exact positive hg (lt_of_lt_of_le (Module.finrank_pos : 0 < Module.finrank ℚ j.K) j.degree)
  have triviality (i : Member g d) (x : SolTorsion i.variety) : x = 0 := by
    obtain ⟨ι,e,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 i.K).1 i.variety

    obtain ⟨n, hn, hx⟩ := x.property.2
    let F := i.variety.divisionEquiv ι e n hn
    let y : ↥(Q473.Main.division i.variety.Points n) := ⟨x.val, hx⟩
    have he : F y = F 0 := by
      funext a
      have ha := a.isLt
      have hdim := i.dimension
      omega
    apply Subtype.ext
    change y.val = (0 : ↥(Q473.Main.division i.variety.Points n)).val
    rw [F.injective he]
  refine ⟨{j}, Set.finite_singleton j, fun i => ⟨j, Set.mem_singleton j, ⟨?_⟩⟩⟩
  refine ⟨{ toFun := fun _ => 0, invFun := fun _ => 0,
            left_inv := fun x => (triviality i x).symm,
            right_inv := fun y => (triviality j y).symm,
            map_add' := fun _ _ => (zero_add _).symm }, ?_⟩
  intro h x
  rw [triviality i x, map_zero]
  exact iff_of_true (AddSubgroup.zero_mem _) (AddSubgroup.zero_mem _)

end Q473Plus



