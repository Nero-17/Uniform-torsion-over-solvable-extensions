import CharacterDegree
import LieActual473Near

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model

theorem character_basis_primitive04 {p g : ℕ} [Fact p.Prime]
    (W : Subgroup (Mat (2*g) p)ˣ)
    (x : Fin (2*g) → AlgebraicClosure ℚ_[p]) (hx : x ≠ 0)
    (line : ∀ u ∈ W, ∃ z : AlgebraicClosure ℚ_[p],
      (u : Mat (2*g) p).map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp
        (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x) :
    ∃ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L ∧ 0 < Module.finrank ℚ_[p] L ∧
      Module.finrank ℚ_[p] L ≤ 2*g ∧ ∃ O : LocalIntegers p L,
        ∃ (u : Fin (2*g) → O.V) (i : Fin (2*g)), u i = 1 ∧
          (∀ a : W, ∃ c : O.V,
            (a.val : Mat (2*g) p).map (algebraMap ℤ_[p] O.V) *ᵥ u = c • u) ∧
          ∀ j : Fin (Module.finrank ℚ_[p] L),
            O.basis.repr (O.basis j * u i) j = 1 ∧
            ∀ n : ℕ, 0 < n →
              PadicInt.toZModPow (p := p) n (O.basis.repr (O.basis j * u i) j) ≠ 0 := by
  obtain ⟨L,hL,hpos,hd,O,u,⟨i,hi⟩,he⟩ := forbid_character_degree W x hx line
  refine ⟨L,hL,hpos,hd,O,u,i,hi,he,?_⟩
  intro j
  have pivot : O.basis.repr (O.basis j * u i) j = 1 := by
    simp [hi]
  refine ⟨pivot, ?_⟩
  intro n hn
  haveI : Fact (1 < p ^ n) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt hn.ne'⟩
  rw [pivot, map_one]
  exact one_ne_zero

#print axioms character_basis_primitive04
end Q473Plus.Lie.Nearby
