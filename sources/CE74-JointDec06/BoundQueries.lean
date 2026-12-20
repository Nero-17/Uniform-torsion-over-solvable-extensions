import ExactJoinTerminal19GreenbergQueries

namespace Q473Plus.Lie
open Greenberg Grid.Model Q473.Main

def terminal19_querySet (C : ℕ → ℕ → ℕ) (D g d : ℕ) : Finset (ℕ × ℕ) :=
  insert (2*g^2, d*((2*g)^2 * ((2*g)^2).factorial))
    (((Finset.range (primeCutoff C D g d + 1)).filter Nat.Prime).image
      (fun p => (2*g^2, d*p^(2*(2*g)^2))))

def terminal19_restrictedTable (C : ℕ → ℕ → ℕ) (D g d i j : ℕ) : ℕ :=
  if (i,j) ∈ terminal19_querySet C D g d then C i j else 0

theorem terminal19_greenberg_restricted_queries (theory : ∀ r, Decomposition r)
    (C : ℕ → ℕ → ℕ) (D g d : ℕ) :
    primeCutoff C D g d = primeCutoff (terminal19_restrictedTable C D g d) D g d ∧
    (∀ h, greenberg_layerBound theory C D g d h =
      greenberg_layerBound theory (terminal19_restrictedTable C D g d) D g d h) ∧
    greenberg_growthCoefficient theory C D g d =
      greenberg_growthCoefficient theory (terminal19_restrictedTable C D g d) D g d := by
  apply terminal19_greenberg_finite_queries
  · unfold terminal19_restrictedTable terminal19_querySet
    exact (if_pos (Finset.mem_insert_self _ _)).symm
  · intro p hp hle
    unfold terminal19_restrictedTable terminal19_querySet
    refine (if_pos (Finset.mem_insert.mpr (Or.inr ?_))).symm
    exact Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hp⟩, rfl⟩

end Q473Plus.Lie
