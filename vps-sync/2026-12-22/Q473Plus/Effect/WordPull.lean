import Q473Plus.Effect.WordExpand
import Q473Plus.Effect.SymImageTransform

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {Ω : Type} [Field Ω] {d r : ℕ}

noncomputable def wordPull (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (v : (Fin d → Fin r) → Ω) (z : Fin d → Fin r) : Ω :=
  ∑ w : Fin d → Fin r, v w * ∏ i, f.symm (Pi.single (z i) 1) (w i)

theorem symPull_word (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (v : (Fin d → Fin r) → Ω) :
    symPull f (∑ w : Fin d → Fin r, C (v w) * ∏ i, X (w i)) =
      ∑ z : Fin d → Fin r, C (wordPull f v z) * ∏ i, X (z i) := by
  classical
  have expand (w : Fin d → Fin r) :
      (∏ i, ∑ j : Fin r, C (f.symm (Pi.single j 1) (w i)) * X j) =
        ∑ z : Fin d → Fin r,
          C (∏ i, f.symm (Pi.single (z i) 1) (w i)) * ∏ i, X (z i) :=
    wordExpand (fun i j => f.symm (Pi.single j 1) (w i))
  simp only [symPull, map_sum, map_mul, map_prod, aeval_C, aeval_X]
  simp only [expand, wordPull, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  rw [Finset.sum_comm] <;> rfl

theorem exists_symPull_word (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (v : (Fin d → Fin r) → Ω) :
    ∃ u : (Fin d → Fin r) → Ω,
      symPull f (∑ w : Fin d → Fin r, C (v w) * ∏ i, X (w i)) =
        ∑ z : Fin d → Fin r, C (u z) * ∏ i, X (z i) :=
  ⟨wordPull f v, symPull_word f v⟩

end Q473Plus.Effect.Atlas.Query


