import HilbertReal24IrredCover
import Mathlib.AlgebraicGeometry.Stalk

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory AlgebraicGeometry

theorem graph24_stalk_component (P : Scheme.{0}) (x : P)
    [IsDomain (P.presheaf.stalk x)] (Z : Set P)
    (hz : Z ∈ irreducibleComponents P) (hx : x ∈ Z) :
    Z = closure (Set.range (P.fromSpecStalk x)) := by
  have ir : IsIrreducible (Set.range (P.fromSpecStalk x)) := by
    rw [← Set.image_univ]
    apply IsIrreducible.image _ _ (P.fromSpecStalk x).continuous.continuousOn
    exact ⟨Set.univ_nonempty, PreirreducibleSpace.isPreirreducible_univ⟩
  have closed := isClosed_of_mem_irreducibleComponents Z hz
  have gen : hz.1.genericPoint ∈ Set.range (P.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact (hz.1.isGenericPoint_genericPoint closed).specializes hx
  have sub : Z ⊆ closure (Set.range (P.fromSpecStalk x)) := by
    have eq : closure ({hz.1.genericPoint} : Set P) = Z :=
      hz.1.isGenericPoint_genericPoint closed
    exact eq ▸ closure_mono (Set.singleton_subset_iff.mpr gen)
  exact Set.Subset.antisymm sub (hz.2 ir.closure sub)

theorem graph24_stalk_cover (P : Scheme.{0})
    (fin : (irreducibleComponents P).Finite)
    (dom : ∀ x : P, IsDomain (P.presheaf.stalk x)) :
    ∃ U : P.OpenCover.{0}, ∀ i, IrreducibleSpace (U.X i) := by
  apply graph24_irred_cover P fin
  intro x Z W hZ hW hx hy
  have : IsDomain (P.presheaf.stalk x) := dom x
  exact (graph24_stalk_component P x Z hZ hx).trans
    (graph24_stalk_component P x W hW hy).symm

end Q473Plus.Effect.Payload.HilbertGroup
