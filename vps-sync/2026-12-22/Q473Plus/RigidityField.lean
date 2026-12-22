import Q473Plus.OriginalBridge

noncomputable section
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety
variable {g d : ℕ}

def fieldLayerEmbedding (i : Member g d) (h : ℕ) :
    ↥(i.variety.fieldTorsion (solvableLayer i.K h)) →+
      ↥(i.variety.fieldTorsion (solvableClosure i.K)) :=
  (i.variety.fieldTorsionEquiv (solvableClosure i.K)).symm.toAddMonoidHom.comp
    ((layers i.variety h).subtype.comp
      ((i.variety.fieldTorsionEquiv (solvableLayer i.K h)).trans
        (layerEquiv i.variety h).symm).toAddMonoidHom)

theorem fieldLayerEmbedding_injective (i : Member g d) (h : ℕ) :
    Function.Injective (fieldLayerEmbedding i h) :=
  (i.variety.fieldTorsionEquiv (solvableClosure i.K)).symm.injective.comp
    (Subtype.val_injective.comp
      ((i.variety.fieldTorsionEquiv (solvableLayer i.K h)).trans
        (layerEquiv i.variety h).symm).injective)

def fieldLayerIdentification (i : Member g d) :
    FilteredEquiv (fun h => (fieldLayerEmbedding i h).range) (layers i.variety) where
  equiv := i.variety.fieldTorsionEquiv (solvableClosure i.K)
  layer h x := by
    let e := i.variety.fieldTorsionEquiv (solvableClosure i.K)
    let f := (i.variety.fieldTorsionEquiv (solvableLayer i.K h)).trans
        (layerEquiv i.variety h).symm
    change e x ∈ layers i.variety h ↔ ∃ y, e.symm (f y).val = x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := f.surjective ⟨e x, hx⟩
      exact ⟨y, by rw [hy]; exact e.symm_apply_apply x⟩
    · rintro ⟨y, hy⟩
      rw [← hy, e.apply_symm_apply]
      exact (f y).property

theorem rigidity_field_towers (fin : FilteredFiniteness g d) :
    ∃ s : Set (Member g d), s.Finite ∧ ∀ i : Member g d, ∃ j ∈ s,
      Nonempty (FilteredEquiv (fun h => (fieldLayerEmbedding i h).range)
        (fun h => (fieldLayerEmbedding j h).range)) := by
  obtain ⟨s, hs, matchTower⟩ := fin
  refine ⟨s, hs, fun i => ?_⟩
  obtain ⟨j, hj, ⟨e⟩⟩ := matchTower i
  exact ⟨j, hj, ⟨((fieldLayerIdentification i).trans e).trans
    (fieldLayerIdentification j).symm⟩⟩

end Q473Plus

