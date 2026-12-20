import FiniteRigidity53

namespace Q473Plus.Cad

variable {G F : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group F]

def imageSeries473 (H : Subgroup F) : ℕ → Subgroup F
  | 0 => H
  | n + 1 => ⁅imageSeries473 H n, imageSeries473 H n⁆

theorem imageClosure473 (ρ : G →* F) (ho : IsOpen (ρ.ker : Set G))
    (H : Subgroup G) :
    H.topologicalClosure.map ρ = H.map ρ := by
  have h : IsOpen (((H.map ρ).comap ρ : Subgroup G) : Set G) := by
    apply Subgroup.isOpen_of_mem_nhds
    apply Filter.mem_of_superset (ho.mem_nhds ρ.ker.one_mem)
    intro x hx
    change ρ x ∈ H.map ρ
    rw [show ρ x = 1 from hx]
    exact Subgroup.one_mem _
  apply le_antisymm
  · apply Subgroup.map_le_iff_le_comap.mpr
    apply closure_minimal _ ((H.map ρ).comap ρ |>.isClosed_of_isOpen h)
    intro x hx
    exact ⟨x, hx, rfl⟩
  · exact Subgroup.map_mono (show H ≤ H.topologicalClosure from fun _ hx => subset_closure hx)

theorem imageDerived473 (ρ : G →* F) (ho : IsOpen (ρ.ker : Set G))
    (H : Subgroup G) (n : ℕ) :
    (D H n).map ρ = imageSeries473 (H.map ρ) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [D, imageClosure473 ρ ho, Subgroup.map_commutator, ih, imageSeries473]

end Q473Plus.Cad
