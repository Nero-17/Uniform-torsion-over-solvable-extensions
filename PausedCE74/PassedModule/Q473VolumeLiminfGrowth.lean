import Q473VolumeGeneralTypeGrowth
open Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem volume_general_type_of_liminf {ι : Type}
    (Y : ℕ → ∀ j, Resolution ι j) (r : ℕ)
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (pos : 0 < liminf (fun n : ℕ => limsup (fun j : ℕ => ENNReal.ofReal
        (((r+1).factorial : ℝ) / (j : ℝ)^(r+1) * finrank ℂ (Y n j).regular /
          (Fintype.card (D n) : ℝ))) atTop) atTop) :
    ∀ᶠ n in atTop, ∃ a : ℝ, 0 < a ∧ ∀ N : ℕ, ∃ j ≥ N,
      a * (j : ℝ)^(r+1) < (finrank ℂ (Y n j).regular : ℝ) := by
  obtain ⟨u, hu, hlt⟩ := exists_between pos
  have fin : u ≠ ⊤ := (hlt.trans_le le_top).ne
  apply volume_general_type_growth Y r (D := D) (ENNReal.toReal_pos hu.ne' fin)
  rw [ENNReal.ofReal_toReal fin]
  exact (eventually_lt_of_lt_liminf hlt).mono fun _ h => h.le

end Q473Plus.Cad
