import s03_772_actual_tower
import s03_772_projection

namespace Q473Plus.Surface.Actual772
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
noncomputable section

local instance compactFourImage (p : ℕ) [Fact p.Prime] : CompactSpace (standardFour ℤ_[p]) :=
  standard_compact _ (standardFour_dual p)

set_option maxHeartbeats 1000000 in
private theorem squares_at {p : ℕ} [Fact p.Prime] (U : Subgroup (fourFactor p))
    (odd : Odd p) (op : IsOpen (U : Set (fourFactor p)))
    (pro : ∀ (G : Type) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
      (q : U →* G), Continuous q → Function.Surjective q → IsPGroup p G) :
    ∀ x : U, ∃ y : U, y ^ 2 = x := by
  have tower : ProPrimeTower p U := (actual_tower U odd op pro).2.2
  let W : OpenSubgroup (fourFactor p) := ⟨U, op⟩
  let : CompactSpace U := isCompact_iff_compactSpace.mp W.isClosed.isCompact
  obtain ⟨T,gr,π,_,pg,closed,anti,sep⟩ := tower
  exact proOdd_square odd π pg closed anti sep

set_option maxHeartbeats 1000000 in
theorem dual_fixed_image {K : Type} [Field K] [NumberField K]
    (ρ : Gal K →* ∀ p, fourFactor p) (cont : Continuous ρ) (image : ρ.range.index = 2)
    (S : Finset ℕ) (odd : ∀ p ∈ S, p.Prime ∧ Odd p)
    (U : ∀ p, Subgroup (fourFactor p)) (op : ∀ p ∈ S, IsOpen (U p : Set (fourFactor p)))
    (pro : ∀ p ∈ S, ∀ (G : Type) [Group G] [Finite G] [TopologicalSpace G]
      [DiscreteTopology G] (q : U p →* G), Continuous q → Function.Surjective q → IsPGroup p G) :
    let H := restrictAt ρ S U
    let E := IntermediateField.fixedField H
    FiniteDimensional K E ∧ E.fixingSubgroup = H ∧
    E.fixingSubgroup.map ρ = Q473.Projection772.restricted S U ⊓ ρ.range ∧
    ∀ p ∈ S, E.fixingSubgroup.map ((Pi.evalMonoidHom fourFactor p).comp ρ) = U p := by
  let H := restrictAt ρ S U
  let E := IntermediateField.fixedField H
  let D : OpenSubgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
    ⟨H, restrictAt_open ρ cont S U op⟩
  have eq : E.fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨H,D.isClosed⟩ : ClosedSubgroup _)
  refine ⟨(InfiniteGalois.isOpen_iff_finite E).mp ?_, eq, ?_, ?_⟩
  · rw [eq]
    exact D.isOpen
  · change E.fixingSubgroup.map ρ = _
    rw [eq]
    ext y
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨hg, g, rfl⟩
    · rintro ⟨hy,g,rfl⟩
      exact ⟨g,hy,rfl⟩
  · intro p hp
    let : Fact p.Prime := ⟨(odd p hp).1⟩
    change E.fixingSubgroup.map ((Pi.evalMonoidHom fourFactor p).comp ρ) = U p
    rw [eq]
    exact restrictAt_exact ρ image S U p hp
      (squares_at (U p) (odd p hp).2 (op p hp) (pro p hp))

end
end Q473Plus.Surface.Actual772
#print axioms Q473Plus.Surface.Actual772.dual_fixed_image
