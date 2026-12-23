import TowerDepthSource
import TowerGreenbergCatalog

noncomputable section
namespace Q473.RealPoints2353
open Q473.Main Q473.Fields Q473.Variety Q473.ModelBridge Q473.PrimeBridge
open Q473Plus Q473Plus.Effect.RankTables

variable {g d : ℕ} (i : Member g d)

def realize (x : SolTorsion i.variety) :
    i.variety.fieldPoints (solvableClosure i.K) :=
  ((i.variety.fieldTorsionEquiv (solvableClosure i.K)).symm x).val

/-- Descend the geometric torsion point over an intermediate field
contained in S and realize it in the common solvable closure. -/
def points (S : Set (AlgebraicClosure i.K)) :
    Set (i.variety.fieldPoints (solvableClosure i.K)) :=
  {p | ∃ E : IntermediateField i.K (AlgebraicClosure i.K),
    (E : Set _) ⊆ S ∧ E ≤ solvableClosure i.K ∧
    ∃ x : SolTorsion i.variety, x.val ∈ torsionOver i.variety E ∧ realize i x = p}

theorem points_mono : Monotone (points i) := by
  rintro S T h p ⟨E, hE, rest⟩
  exact ⟨E, Set.Subset.trans hE h, rest⟩

theorem points_layer (h : ℕ) :
    points i (solvableLayer i.K h : Set _) = Set.range (towerLayerMap i h) := by
  ext p
  constructor
  · rintro ⟨E, hE, _, x, hx, rfl⟩
    have incl : E ≤ solvableLayer i.K h := hE
    have mem : x ∈ layers i.variety h :=
      ⟨fun σ hσ => hx.1 σ (IntermediateField.fixingSubgroup_le incl hσ), hx.2⟩
    let y : ↥(layers i.variety h) := ⟨x, mem⟩
    let a := i.variety.fieldTorsionEquiv (solvableLayer i.K h)
    let b := layerEquiv i.variety h
    refine ⟨a.symm (b y), ?_⟩
    change realize i (b.symm (a (a.symm (b y)))).val = realize i x
    rw [a.apply_symm_apply, b.symm_apply_apply]
  · rintro ⟨z, rfl⟩
    let y := (layerEquiv i.variety h).symm
      (i.variety.fieldTorsionEquiv (solvableLayer i.K h) z)
    exact ⟨solvableLayer i.K h, Set.Subset.rfl, solvableLayer_le_solvableClosure i.K h,
      y.val, y.property, rfl⟩

end Q473.RealPoints2353
