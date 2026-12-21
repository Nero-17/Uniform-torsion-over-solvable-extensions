import ClassDominant
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.Topology.KrullDimension

open AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace Q473Plus.Effect.Payload

attribute [local instance] specializationOrder

theorem hilbert_branch_dimension_le {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [T0Space X] [T0Space Y] [QuasiSober X] [QuasiSober Y]
    (f : X → Y) (hc : Continuous f) (hi : Function.Injective f) :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  have hm : Monotone f := by
    intro a b h
    exact Specializes.map h hc
  have hs : StrictMono f := hm.strictMono_of_injective hi
  exact krullDim_le_of_strictMono _
    ((irreducibleSetEquivPoints (α := Y)).symm.strictMono.comp
      (hs.comp (irreducibleSetEquivPoints (α := X)).strictMono))

theorem hilbert_branch_image_bound {X Y : Scheme.{0}} (g : X ⟶ Y)
    [LocallyOfFiniteType g] (hi : Function.Injective g)
    (Z : irreducibleComponents X) (z : X) (hz : IsGenericPoint z Z.val)
    [QuasiSober Z.val] [QuasiSober (closure ({g z} : Set Y))] :
    LocallyQuasiFinite g ∧
      topologicalKrullDim Z.val ≤ topologicalKrullDim (closure ({g z} : Set Y)) := by
  refine ⟨LocallyQuasiFinite.of_injective hi, ?_⟩
  have sub : Z.val ⊆ g ⁻¹' closure ({g z} : Set Y) := by
    change closure ({z} : Set X) = Z.val at hz
    rw [← hz]
    apply closure_minimal _ (isClosed_closure.preimage g.continuous)
    exact Set.singleton_subset_iff.mpr (subset_closure (Set.mem_singleton _))
  apply hilbert_branch_dimension_le
    (fun a : Z.val => (⟨g a.val, sub a.property⟩ : closure ({g z} : Set Y)))
  · exact (g.continuous.comp continuous_subtype_val).subtype_mk _
  · intro a b h
    exact Subtype.ext (hi (congrArg Subtype.val h))

end Q473Plus.Effect.Payload
