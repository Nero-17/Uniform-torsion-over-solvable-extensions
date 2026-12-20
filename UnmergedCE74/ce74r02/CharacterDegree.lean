import ExactJoinFinite19Character
import LieActual473Near

namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model Q473.GroupTheory Q473.Rank Q473.Limit

theorem forbid_character_degree {p g : ℕ} [Fact p.Prime]
    (W : Subgroup (Mat (2*g) p)ˣ)
    (x : Fin (2*g) → AlgebraicClosure ℚ_[p]) (hx : x ≠ 0)
    (line : ∀ u ∈ W, ∃ z : AlgebraicClosure ℚ_[p],
      (u : Mat (2*g) p).map ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp
        (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = z • x) :
    ∃ χ : W → AlgebraicClosure ℚ_[p],
      let L := IntermediateField.adjoin ℚ_[p] (Set.range χ)
      Module.finrank ℚ_[p] L ≤ 2*g ∧
      (∀ u : W, (u.val : Mat (2*g) p).map
        ((algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])).comp
          (algebraMap ℤ_[p] ℚ_[p])) *ᵥ x = χ u • x) ∧
      ∃ w : Fin (2*g) → L, w ≠ 0 ∧ ∀ u : W, ∃ z : L,
        (z : AlgebraicClosure ℚ_[p]) = χ u ∧
        ((u.val : Mat (2*g) p).map (algebraMap ℤ_[p] ℚ_[p])).map
          (algebraMap ℚ_[p] L) *ᵥ w = z • w := by
  classical
  choose χ hχ using fun u : W => line u.val u.property
  let A := fun u : W => (u.val : Mat (2*g) p).map (algebraMap ℤ_[p] ℚ_[p])
  have eigen : ∀ u : W, (A u).map (algebraMap ℚ_[p] (AlgebraicClosure ℚ_[p])) *ᵥ x =
      χ u • x := fun u => hχ u
  obtain ⟨hd, ψ, hψ, w, hw, he⟩ := weightField_degree_and_descent A χ x hx eigen
  rw [Fintype.card_fin] at hd
  exact ⟨χ, hd, hχ, w, hw, fun u => ⟨ψ u, hψ u, he u⟩⟩

end Q473Plus.Lie.Nearby
