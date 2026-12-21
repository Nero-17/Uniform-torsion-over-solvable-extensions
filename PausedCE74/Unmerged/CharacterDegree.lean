import Q473Plus.Lie.LocalExistence
import LieActual473Near

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model

theorem forbid_character_degree {p g : ℕ} [Fact p.Prime]
    (W : Subgroup (Mat (2*g) p)ˣ)
    (x : Fin (2*g) → AlgebraicClosure ℚ_[p]) (hx : x ≠ 0)
    (line : ∀ u ∈ W, ∃ z : AlgebraicClosure ℚ_[p],
      (u : Mat (2*g) p).map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp
        (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x) :
    ∃ L : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]),
      FiniteDimensional ℚ_[p] L ∧ 0 < Module.finrank ℚ_[p] L ∧
      Module.finrank ℚ_[p] L ≤ 2*g ∧ ∃ O : LocalIntegers p L,
        ∃ u : Fin (2*g) → O.V, (∃ i, u i = 1) ∧ ∀ a : W, ∃ c : O.V,
          (a.val : Mat (2*g) p).map (algebraMap ℤ_[p] O.V) *ᵥ u = c • u := by
  obtain ⟨L,hL,hd,O,u,hu,hg⟩ := weight_integral W x hx line
    (fun L hL => by letI := hL; exact local_existence p L)
  letI := hL
  exact ⟨L,hL,Module.finrank_pos,hd,O,u,hu,hg⟩

#print axioms forbid_character_degree
end Q473Plus.Lie.Nearby
