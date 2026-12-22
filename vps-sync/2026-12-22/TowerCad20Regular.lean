import Mathlib
namespace Q473Plus.Cad

variable {F M : Type*} [Field F] [AddCommMonoid M] {m n : ℕ}

def regularExpressions (E : F → (Fin m → Fin n → F) → M)
    (R : Subring F) : Set M :=
  {x | ∃ a : F, a ∈ R ∧ ∃ b : Fin m → Fin n → F,
    (∀ i j, b i j ∈ R) ∧ E a b = x}

theorem regularity_at_centres (E : F → (Fin m → Fin n → F) → M)
    (centres valuations : Set (Subring F))
    (proper : ∀ V ∈ valuations, ∃ R ∈ centres, R ≤ V)
    {s : M}
    (hs : ∀ R ∈ centres, s ∈ AddSubmonoid.closure (regularExpressions E R)) :
    ∀ V ∈ valuations, s ∈ AddSubmonoid.closure (regularExpressions E V) := by
  intro V hV
  obtain ⟨R, hR, hRV⟩ := proper V hV
  refine AddSubmonoid.closure_mono ?_ (hs R hR)
  rintro x ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, hRV ha, b, fun i j => hRV (hb i j), rfl⟩

end Q473Plus.Cad
