import ImageTower473

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Cad

theorem tower74_finite_families {K : Type} [Field K] [NumberField K]
    (analytic : GeometricUniformisation) (A : AbelianVariety K) (N : ℕ) [NeZero N] :
    (Set.range fun H : Subgroup (Field.absoluteGaloisGroup K) =>
      fun n => division A.Points N ⊓ fixed53 (D H n)).Finite := by
  classical
  obtain ⟨ι, u, _⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 A
  let e := (A.divisionEquiv ι u N (Nat.pos_of_ne_zero (NeZero.ne N))).toEquiv
  letI : Finite ↥(division A.Points N) := Finite.of_injective e e.injective
  let f := fun H : Subgroup (Field.absoluteGaloisGroup K) => H.map (tower74_rep A N)
  let r := fun t : Set.range f => Classical.choose t.property
  apply (Set.finite_range (fun t : Set.range f =>
    fun n => division A.Points N ⊓ fixed53 (D (r t) n))).subset
  rintro _ ⟨H,rfl⟩
  refine ⟨⟨f H,H,rfl⟩, tower74_same_image analytic A N _ _ ?_⟩
  exact Classical.choose_spec (show f H ∈ Set.range f from ⟨H,rfl⟩)

end Q473Plus.Effect.RankTables
