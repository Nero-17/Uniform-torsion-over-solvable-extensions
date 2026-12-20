import SearchExtend19Prefix

namespace Q473Plus.Effect.FiniteProof.Extend19
variable {α : Type} (F : ℕ → Type) [∀ n, Field (F n)]
    (c : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

def layerCoeff : ∀ n, ℕ → F n
  | 0 => c 0
  | n+1 => prefixCoeff (layerCoeff n) (c (n+1)) (f n) (N n)

theorem layerSurj (h : ∀ n, Function.Surjective (c n)) :
    ∀ n, Function.Surjective (layerCoeff F c f N n)
  | 0 => h 0
  | n+1 => prefixSurj _ _ _ _ (h (n+1))

def layerAllowed (layer : α → ℕ) (a b : α) (t : ℕ) : Bool :=
  decide (layer b = layer a ∨ (layer b = layer a + 1 ∧ t ≤ N (layer a)))

theorem layerSafe (layer : α → ℕ) (a b : α) (t : ℕ)
    (ok : layerAllowed N layer a b t = true) :
    ∃ g : F (layer a) →+* F (layer b),
      ∀ i < t, layerCoeff F c f N (layer b) i = g (layerCoeff F c f N (layer a) i) := by
  rcases of_decide_eq_true ok with e | ⟨e,le⟩
  · rw [e]
    exact ⟨RingHom.id _,fun _ _ => rfl⟩
  · rw [e]
    refine ⟨f (layer a),fun i hi => ?_⟩
    rw [layerCoeff, prefixCoeff, if_pos (hi.trans_le le)]

#print axioms layerSafe
#print axioms layerSurj
end Q473Plus.Effect.FiniteProof.Extend19
