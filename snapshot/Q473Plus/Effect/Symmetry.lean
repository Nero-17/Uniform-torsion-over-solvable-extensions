import Q473Plus.Effect.Stabilizes
import Q473Plus.Effect.UnitExists
import Q473Plus.Effect.InversionTest
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial Matrix
variable {R k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω] {m r p : ℕ}

def symmetry (one : R) (base : Fin p → I) (origin : Fin r → I)
    (variety : Query R (Fin p ⊕ Fin 1 × Fin r)) (graph : Query R (Fin p ⊕ Fin 3 × Fin r))
    (g : Fin m → Formula (R ⊕ (Fin r × Fin r ⊕ I)) (Fin r)) : Query R I :=
  unitExists one r (.both
    (inversionTest one (fun i j => .inl (i,j)) (Sum.inr ∘ base) (Sum.inr ∘ origin) variety graph)
    (stabilizes one (fun i j => .inl (i,j)) g))

theorem symmetry_spec [Infinite Ω] (ref : HermannBound Ω) (c : R → k) (one : R)
    (hc : c one = 1) (base : Fin p → I) (origin : Fin r → I)
    (variety : Query R (Fin p ⊕ Fin 1 × Fin r)) (graph : Query R (Fin p ⊕ Fin 3 × Fin r))
    (g : Fin m → Formula (R ⊕ (Fin r × Fin r ⊕ I)) (Fin r)) (x : I → Ω) :
    holds c (symmetry one base origin variety graph g) x ↔
    ∃ M : (Matrix (Fin r) (Fin r) Ω)ˣ,
      (∀ u : Fin r → Ω, u ≠ 0 ∧ holds c variety (Sum.elim (x ∘ base) (fun j => u j.2)) →
        holds c graph (Sum.elim (x ∘ base) (triple u (M.val *ᵥ u) (x ∘ origin)))) ∧
      let b := familyCoeff c (Sum.elim (fun ij : Fin r × Fin r => M.val ij.1 ij.2) x)
      Ideal.span (Set.range fun i => aeval (fun j => ∑ l, C (M.val j l) * X l)
        ((g i).poly b)) = equations b g := by
  rw [symmetry,unitExists_spec c one hc]
  apply exists_congr
  intro M
  rw [holds,inversionTest_spec,stabilizes_spec ref c one hc]
  rfl
end Q473Plus.Effect.Atlas.Query
