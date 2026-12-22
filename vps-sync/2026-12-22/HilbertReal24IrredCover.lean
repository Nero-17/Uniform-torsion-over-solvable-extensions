import HilbertReal24ByComponent
import Mathlib.Topology.NoetherianSpace

namespace Q473Plus.Effect.Payload.HilbertGroup
open CategoryTheory AlgebraicGeometry

theorem graph24_irred_cover (P : Scheme.{0})
    (fin : (irreducibleComponents P).Finite)
    (unique : ∀ (x : P) (Z W : Set P), Z ∈ irreducibleComponents P →
      W ∈ irreducibleComponents P → x ∈ Z → x ∈ W → Z = W) :
    ∃ U : P.OpenCover.{0}, ∀ i, IrreducibleSpace (U.X i) := by
  have op : ∀ Z : ↥(irreducibleComponents P), IsOpen (Z.val : Set P) := by
    intro Z
    have eq : Z.val = (⋃₀ (irreducibleComponents P \ {Z.val}))ᶜ := by
      ext x
      constructor
      · intro hx
        rintro ⟨W, hw, hxw⟩
        exact hw.2 (show W = Z.val from unique x W Z.val hw.1 Z.property hxw hx)
      · intro hx
        have hc := irreducibleComponent_mem_irreducibleComponents x
        have hm : x ∈ irreducibleComponent x := mem_irreducibleComponent
        by_contra bad
        apply hx
        refine ⟨irreducibleComponent x, ⟨hc, ?_⟩, hm⟩
        intro he
        change irreducibleComponent x = Z.val at he
        exact bad (he ▸ hm)
    rw [eq, Set.sUnion_eq_biUnion, isOpen_compl_iff]
    exact fin.sdiff.isClosed_biUnion fun W hw => isClosed_of_mem_irreducibleComponents W hw.1
  let V : ↥(irreducibleComponents P) → P.Opens := fun Z => ⟨Z.val, op Z⟩
  have cover : (⨆ i, V i) = ⊤ := by
    apply top_unique
    intro x _
    apply TopologicalSpace.Opens.mem_iSup.mpr
    exact ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩,
      mem_irreducibleComponent⟩
  refine ⟨P.openCoverOfIsOpenCover V cover, ?_⟩
  intro i
  change IrreducibleSpace (V i).toScheme
  exact Subtype.irreducibleSpace i.property.1

end Q473Plus.Effect.Payload.HilbertGroup
