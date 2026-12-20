import CadOpenRange
import Q473Plus.Cad.Transport

namespace Q473Plus.Cad

variable {G Γ ι : Type*} [Group G] [Group Γ] [MulAction G ι]

theorem cad_projection_index_eq (π : G →* Γ) (L : Subgroup G)
    (ker : π.ker ≤ L) : (L.map π.rangeRestrict).index = L.index := by
  rw [← Subgroup.index_comap_of_surjective _ π.rangeRestrict_surjective]
  have equality : (L.map π.rangeRestrict).comap π.rangeRestrict = L := by
    ext x
    constructor
    · rintro ⟨y, hy, eq⟩
      have he : π y = π x := congrArg Subtype.val eq
      have h : y⁻¹ * x ∈ π.ker := by
        change π (y⁻¹ * x) = 1
        rw [map_mul, map_inv, he, inv_mul_cancel]
      simpa only [← mul_assoc, mul_inv_cancel, one_mul] using L.mul_mem hy (ker h)
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [equality]

namespace StalkAction

variable [TopologicalSpace G] [TopologicalSpace Γ] [TopologicalSpace ι]

def configCoordinates (A : StalkAction G Γ ι) (g : G) : (ι → Γ) × (ι → ι) :=
  (A.act g, fun i => g • i)

theorem continuous_block_of_coordinates (A : StalkAction G Γ ι)
    (ht : ‹TopologicalSpace G› = TopologicalSpace.induced A.configCoordinates inferInstance)
    (i : ι) : Continuous (A.onBlock i) := by
  have hc : Continuous A.configCoordinates := by
    rw [ht]
    exact continuous_induced_dom
  exact ((continuous_apply i).comp hc.fst).comp continuous_subtype_val

theorem open_block_in_range [IsTopologicalGroup Γ] [T2Space Γ]
    (A : StalkAction G Γ ι)
    (ht : ‹TopologicalSpace G› = TopologicalSpace.induced A.configCoordinates inferInstance)
    (i : ι) [CompactSpace (MulAction.stabilizer G i)]
    (H : Subgroup G) (closed : IsClosed (H : Set G)) [H.FiniteIndex] :
    CompactSpace (A.onBlock i).range ∧
    IsOpen (blockImage (MulAction.stabilizer G i) (A.onBlock i).rangeRestrict H :
      Set (A.onBlock i).range) ∧
    (blockImage (MulAction.stabilizer G i) (A.onBlock i).rangeRestrict H).index ≤
      (H.comap (MulAction.stabilizer G i).subtype).index := by
  obtain ⟨compact, _, _, op, bound⟩ := cad_open_range (A.onBlock i)
    (A.continuous_block_of_coordinates ht i) (H.comap (MulAction.stabilizer G i).subtype)
    (closed.preimage continuous_subtype_val)
  exact ⟨compact, op, bound⟩

end StalkAction
end Q473Plus.Cad
