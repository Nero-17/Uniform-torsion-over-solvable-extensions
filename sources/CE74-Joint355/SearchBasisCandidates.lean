import SearchCoeffAtlas

namespace Q473Plus.Effect.FiniteProof
open NumberField Payload
set_option synthInstance.maxSize 4500

def basisCandidates (j : ℕ) : Option (List Coeff × List Coeff) :=
  Encodable.decode j

theorem basisCandidates_hit {K L : Type} [Field K] [Field L] [Algebra K L]
    [NumberField L] [DecidableEq L] (α : L) (f : Coeff) (rep : Payload.Represents f α)
    {m z : ℕ} (b : Module.Basis (Fin m) K L) (basis : Module.Basis (Fin z) ℤ (𝓞 L)) :
    ∃ (j : ℕ) (W : Fin m → Coeff) (V : Fin z → Coeff),
      basisCandidates j = some (List.ofFn W, List.ofFn V) ∧
      (∀ i, Payload.value α (W i) = b i) ∧
      (∀ i, Payload.value α (V i) = (basis i : L)) := by
  let code := Payload.encode α rep.2
  let W := fun i => (code (b i)).val
  let V := fun i => (code (basis i : L)).val
  exact ⟨Encodable.encode (List.ofFn W, List.ofFn V), W, V,
    Encodable.encodek _, fun i => (code (b i)).property,
    fun i => (code (basis i : L)).property⟩

#print axioms basisCandidates_hit
end Q473Plus.Effect.FiniteProof
