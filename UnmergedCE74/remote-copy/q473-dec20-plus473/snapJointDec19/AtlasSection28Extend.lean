import AtlasSection27Kernel
import AtlasParamPull

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K L : Type} [Field K] [Field L] [Algebra K L] {r p c d : ℕ}

def Transition27.relabel (t : Transition27 K r p c) (f : Fin c → Fin d) :
    Transition27 K r p d where
  X j i := (t.X j i).relabel (Sum.map id f)
  Y j i := (t.Y j i).relabel (Sum.map id f)
  Z j := (t.Z j).relabel (Sum.map id f)
  W j := (t.W j).relabel (Sum.map id f)

theorem Transition27.specialize_relabel (t : Transition27 K r p c)
    (z : Fin c → L) (f : Fin c → Fin d) (v : Fin d → L) (hv : v ∘ f = z) :
    (∀ j i, specializeGraphParameter v ((t.relabel f).X j i) = specializeGraphParameter z (t.X j i)) ∧
    (∀ j i, specializeGraphParameter v ((t.relabel f).Y j i) = specializeGraphParameter z (t.Y j i)) ∧
    (∀ j, specializeGraphParameter v ((t.relabel f).Z j) = specializeGraphParameter z (t.Z j)) ∧
    (∀ j, specializeGraphParameter v ((t.relabel f).W j) = specializeGraphParameter z (t.W j)) := by
  have eqn (P : Formula K (Fin p ⊕ Fin c)) :
      specializeGraphParameter v (P.relabel (Sum.map id f)) = specializeGraphParameter z P := by
    rw [specializeGraphParameter_relabel, hv]
  exact ⟨fun j i => eqn (t.X j i), fun j i => eqn (t.Y j i),
    fun j => eqn (t.Z j), fun j => eqn (t.W j)⟩

#print axioms Transition27.specialize_relabel
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
