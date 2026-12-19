import Mathlib
import Q473.Division.Tower
import Q473.Group.Derived

/-! # The two branches of the Rasmussen–Tamagawa bound -/

namespace Q473.Division

universe u v w

variable {G : Type u} [Group G] {U : Type*} [CommGroup U]
    {T : ℕ → Type v} {p : ℕ}

/-- The subvariety comes with actual injections of its torsion sets at all levels.
The first parameter of CM is the subgroup defining the new ground field. -/
structure CMFactor (ρ : ∀ n, G →* Equiv.Perm (T n))
    (CM : ∀ H : Subgroup G, ℕ → ∀ X : ℕ → Type w, (∀ n, H →* Equiv.Perm (X n)) → Prop)
    (g extensionBound : ℕ) where
  H : Subgroup G
  finiteIndex : H.FiniteIndex
  boundedIndex : H.index ≤ extensionBound
  dimension : ℕ
  positive : 0 < dimension
  dim_le : dimension ≤ g
  X : ℕ → Type w
  action : ∀ n, H →* Equiv.Perm (X n)
  cm : CM H dimension X action
  inclusion : ∀ n, X n ↪ T n
  equivariant : ∀ n (s : H) (x : X n), inclusion n (action n s x) = ρ n s (inclusion n x)

variable {ρ : ∀ n, G →* Equiv.Perm (T n)}
    {CM : ∀ H : Subgroup G, ℕ → ∀ X : ℕ → Type w, (∀ n, H →* Equiv.Perm (X n)) → Prop}
    {g extensionBound : ℕ}

theorem CMFactor.ker_le (F : CMFactor ρ CM g extensionBound) (n : ℕ) :
    ((ρ n).comp F.H.subtype).ker ≤ (F.action n).ker := by
  intro s hs
  have h : ρ n s = 1 := MonoidHom.mem_ker.mp hs
  apply MonoidHom.mem_ker.mpr
  apply Equiv.ext
  intro x
  apply (F.inclusion n).injective
  rw [F.equivariant, h]
  rfl

/-- The maximum ranges only over the possible positive dimensions. -/
def divisionPrimeBound (g d extensionBound primeBound : ℕ) (lombardo : ℕ → ℕ → ℕ) : ℕ :=
  max primeBound ((Finset.Icc 1 g).sup (lombardo (d * extensionBound)))

/-- A nonzero vector of the first layer is fixed by some derived group. -/
theorem LevelProP.first_layer [Fact p.Prime] [Finite (T 0)] {χ : G →* U}
    (hp : LevelProP p χ ρ) :
    ∃ h : ℕ, ∀ s ∈ Subgroup.derivedSeries G h, ∀ x : T 0, ρ 0 s x = x := by
  obtain ⟨⟨h, hh⟩⟩ := hp.solvable
  refine ⟨h, fun s hs x => ?_⟩
  rw [(Q473.GroupTheory.derivedSeries_range_eq_bot_iff (ρ 0) h).mp hh s hs]
  rfl

/-- Lombardo's CM theorem is used with a degree upper bound and the exact
positive dimension of the subvariety. The other branch only needs the
prime bound for a single nonzero point fixed by a derived group. -/
theorem rasmussen_tamagawa [Fact p.Prime] [Finite (T 0)] [Zero (T 0)] [Nontrivial (T 0)]
    (χ : G →* U) (hp : LevelProP p χ ρ)
    (degree d primeBound : ℕ) (hd : degree ≤ d)
    (lombardo : ℕ → ℕ → ℕ) (hasCM : Prop)
    (hfactor : hasCM → Nonempty (CMFactor ρ CM g extensionBound))
    (hprime : ¬ hasCM → ∀ x : T 0, x ≠ 0 →
      (∃ h : ℕ, ∀ s ∈ Subgroup.derivedSeries G h, ρ 0 s x = x) → p ≤ primeBound)
    (hLombardo : ∀ (H : Subgroup G), H.FiniteIndex → ∀ b : ℕ, degree * H.index ≤ b →
      ∀ m : ℕ, 0 < m → ∀ (X : ℕ → Type w) (σ : ∀ n, H →* Equiv.Perm (X n)),
      CM H m X σ → LevelProP p (χ.comp H.subtype) σ → p ≤ lombardo b m) :
    p ≤ divisionPrimeBound g d extensionBound primeBound lombardo := by
  classical
  by_cases hc : hasCM
  · obtain ⟨F⟩ := hfactor hc
    have hX := hp.subvariety F.H.subtype F.action F.ker_le
    have hbound := hLombardo F.H F.finiteIndex (d * extensionBound)
      (Nat.mul_le_mul hd F.boundedIndex) F.dimension F.positive F.X F.action F.cm hX
    apply le_max_of_le_right
    exact hbound.trans (Finset.le_sup
      (f := lombardo (d * extensionBound))
      (Finset.mem_Icc.mpr ⟨F.positive, F.dim_le⟩))
  · obtain ⟨x, hx⟩ := exists_ne (0 : T 0)
    obtain ⟨h, hh⟩ := hp.first_layer
    exact le_max_of_le_left (hprime hc x hx ⟨h, fun s hs => hh s hs x⟩)

end Q473.Division
