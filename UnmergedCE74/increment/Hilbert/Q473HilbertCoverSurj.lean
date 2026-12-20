import ClassDominant
import ClassPurity

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Q473Plus.Effect.Payload

theorem hilbert_surjective_of_chart_lifts {X Y : Scheme.{0}}
    (g : X ⟶ Y) (V : Y.OpenCover.{0})
    (lift : ∀ j, V.X j ⟶ X) (comm : ∀ j, lift j ≫ g = V.f j) :
    Function.Surjective g := by
  intro y
  have hy : y ∈ (⨆ j, (V.f j).opensRange) := by
    rw [V.iSup_opensRange]
    trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  change y ∈ Set.range (V.f j) at hj
  obtain ⟨z, rfl⟩ := hj
  refine ⟨lift j z, ?_⟩
  change (lift j ≫ g) z = V.f j z
  rw [comm j]

theorem hilbert_integral_of_chart_lifts {X Y : Scheme.{0}}
    [IsReduced X] [IsIntegral Y] (g : X ⟶ Y) (V : Y.OpenCover.{0})
    (lift : ∀ j, V.X j ⟶ X) (comm : ∀ j, lift j ≫ g = V.f j)
    (inj : Function.Injective g)
    (dominates : ∀ Z : irreducibleComponents X,
      ∃ z : X, IsGenericPoint z Z.val ∧ g z = genericPoint Y) :
    IsIntegral X :=
  hilbert_integral_of_generic_images g
    ⟨inj, hilbert_surjective_of_chart_lifts g V lift comm⟩ dominates

#print axioms hilbert_integral_of_chart_lifts
end Q473Plus.Effect.Payload
