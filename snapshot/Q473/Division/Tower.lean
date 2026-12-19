import Mathlib
import Q473.Division.Restriction
import Q473.Division.ModImage

namespace Q473.Division

variable {G U : Type*} [Group G] [CommGroup U]
    {T : ℕ → Type*}

/-- Level zero is the p-torsion and level n is the p^(n+1)-torsion. -/
def divisionKernel (ρ : ∀ n, G →* Equiv.Perm (T n)) : Subgroup G :=
  ⨅ n, (ρ n).ker

def LevelProP (p : ℕ) (χ : G →* U) (ρ : ∀ n, G →* Equiv.Perm (T n)) : Prop :=
  ∀ n, IsPGroup p (χ.ker.map (ρ n))

theorem LevelProP.solvable {p : ℕ} [Fact p.Prime] [Finite (T 0)]
    {χ : G →* U} {ρ : ∀ n, G →* Equiv.Perm (T n)}
    (h : LevelProP p χ ρ) : Group.IsSolvable (ρ 0).range :=
  solvable_range_of_pgroup_ker χ (ρ 0) (h 0)

theorem LevelProP.subvariety {p : ℕ}
    {χ : G →* U} {ρ : ∀ n, G →* Equiv.Perm (T n)}
    (h : LevelProP p χ ρ) {D : Type*} [Group D] (f : D →* G)
    {X : ℕ → Type*} (σ : ∀ n, D →* Equiv.Perm (X n))
    (hker : ∀ n, ((ρ n).comp f).ker ≤ (σ n).ker) :
    LevelProP p (χ.comp f) σ :=
  fun n => pgroup_of_subvariety f χ.ker (ρ n) (σ n) (hker n) (h n)

end Q473.Division
