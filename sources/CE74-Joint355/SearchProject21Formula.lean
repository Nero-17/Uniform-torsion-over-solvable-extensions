import SearchProject21Geo
import SearchLeaf19Table
namespace Q473Plus.Effect.FiniteProof.Project19
open Extend19 Atlas Atlas.Query Leaf19
variable {ι K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def rowFormula {n : ℕ} (enc : ℕ → K) (idx : ι → Fin n)
    (E G : List (EquationCode ι)) : Query K (Fin n) :=
  rename idx (.both (equations (0 : K) 1 enc E) (opensList enc G))

theorem rowFormula_spec {n : ℕ} (enc : ℕ → K) (idx : ι → Fin n)
    (E G : List (EquationCode ι)) (row : Fin n → Ω) (x : ι → K)
    (compat : row ∘ idx = algebraMap K Ω ∘ x) :
    holds id (rowFormula enc idx E G) row ↔
      satisfies (E.map (decodeEquation enc)) (G.map (decodeEquation enc)) x := by
  rw [rowFormula,holds_rename,compat,holds,equations_spec (0 : K) 1 enc id rfl rfl,
    opensList_spec]
  have hz : ∀ z : K, algebraMap K Ω z = 0 ↔ z = 0 := fun z =>
    ⟨fun h => (algebraMap K Ω).injective (h.trans (map_zero _).symm),fun h => by rw [h,map_zero]⟩
  simp only [satisfies, sample_eval, hz, ne_eq, Function.id_comp]

theorem rowAppendSat (e₁ n₁ e₂ n₂ : List (MvPolynomial ι K)) (x : ι → K) :
    satisfies (e₁ ++ e₂) (n₁ ++ n₂) x ↔
      satisfies e₁ n₁ x ∧ satisfies e₂ n₂ x := by
  simp only [satisfies, List.mem_append, or_imp, forall_and]
  exact and_and_and_comm

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ n, Field (F n)] (cs : ∀ n, ℕ → F n)
    (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

def rowSelf (a : wideNode J D) (m : ℕ)
    (p : ImageCoordinates J F cs f N a (Finset.range m)) (keep : ℕ → Prop) :
    RowTransport J F cs f N a a m p keep where
  base := p.base
  idx := Equiv.refl _
  emb := RingHom.id _
  sat := fun _ _ h _ => h

#print axioms rowSelf
#print axioms rowFormula_spec
#print axioms rowAppendSat
end Q473Plus.Effect.FiniteProof.Project19
