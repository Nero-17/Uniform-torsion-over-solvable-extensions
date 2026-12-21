import HilbertSingleProjection
import HilbertSingleDetect
namespace Q473Plus.Effect.Payload.HilbertSingle
variable {L : Type} [Field L] {n d : ℕ}

def indexMap (s : Finset (Exp n d)) : ↥s ↪ Exp n d := ⟨Subtype.val, Subtype.val_injective⟩

theorem chart_cover (S : Submodule L (Exp n d → L)) :
    ∃ s : Finset (Exp n d), ∃ z : Free (indexMap s) → L,
      LinearIndependent L (chartRow (indexMap s) (pad (indexMap s) z)) ∧
      Submodule.span L (Set.range (chartRow (indexMap s) (pad (indexMap s) z))) = S := by
  obtain ⟨s,e,h⟩ := projection_exists S
  exact ⟨s,chart_of_projection (indexMap s) S e h⟩

#print axioms chart_cover
end Q473Plus.Effect.Payload.HilbertSingle
