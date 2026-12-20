import Filter
import FastFixed

namespace Q473

theorem closedDerived_fixed_mod_pow {G R ι : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [T2Space R] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix ι ι R) (p : R) (hρ : Continuous ρ)
    (U : Subgroup G) (r : ℕ) (initial : U ≤ congruenceDepth ρ p r)
    (h : ℕ) {x : G} (hx : x ∈ closedDerivedIterate U h)
    (v : ι → R) (i : ι) :
    p ^ (r * 2 ^ h) ∣ (ρ x).mulVec v i - v i := by
  letI : CompactSpace (Matrix ι ι R) := inferInstanceAs (CompactSpace (ι → ι → R))
  have hmem : ∃ a : Matrix ι ι R, ρ x - 1 = p ^ (r * 2 ^ h) • a :=
    closedDerivedIterate_congruence ρ p hρ U r initial h hx
  obtain ⟨a, ha⟩ := hmem
  exact matrix_fixed_mod_pow (r := r) (h := h) (p := p) (M := ρ x) (a := a) ha v i

end Q473
-- Specialize the compact congruence filtration to matrices after the closure step.
