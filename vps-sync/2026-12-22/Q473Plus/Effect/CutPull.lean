import Q473Plus.Effect.WordFormula

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R I k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {d l : ℕ}

def cutPull (one : R) (C : (Fin d → Fin l) → Formula R I)
    (H : Fin l → Formula R I) : Formula R I :=
  matrixSum one fun j : Fin (l ^ d) =>
    .mul (C (finFunctionFinEquiv.symm j))
      (formulaProd one fun i : Fin d => H (finFunctionFinEquiv.symm j i))

theorem cutPull_eval (c : R → k) (one : R) (hc : c one = 1)
    (C : (Fin d → Fin l) → Formula R I) (H : Fin l → Formula R I) (y : I → Ω) :
    aeval y ((cutPull one C H).poly c) =
      ∑ w, aeval y ((C w).poly c) * ∏ i, aeval y ((H (w i)).poly c) := by
  rw [cutPull,matrixSum_poly,map_sum]
  simp only [Formula.poly,map_mul,formulaProd_eval c one hc]
  exact (finFunctionFinEquiv : (Fin d → Fin l) ≃ Fin (l ^ d)).symm.sum_comp
    (fun w => aeval y ((C w).poly c) * ∏ i, aeval y ((H (w i)).poly c))

theorem cutPull_change {L : Type} [Field L] (r : L →+* Ω)
    (c : R → k) (one : R) (hc : c one = 1)
    (C : (Fin d → Fin l) → Formula R I) (H : Fin l → Formula R I) (y : I → Ω)
    (coeff : (Fin d → Fin l) → L) (x : Fin l → L) (u : Ω) (hu : u ≠ 0)
    (coeffs : ∀ w, aeval y ((C w).poly c) = r (coeff w))
    (coords : ∀ i, aeval y ((H i).poly c) = u * r (x i)) :
    aeval y ((cutPull one C H).poly c) = 0 ↔ ∑ w, coeff w * ∏ i, x (w i) = 0 := by
  rw [cutPull_eval c one hc]
  have e : (∑ w, aeval y ((C w).poly c) * ∏ i, aeval y ((H (w i)).poly c)) =
      u ^ d * r (∑ w, coeff w * ∏ i, x (w i)) := by
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    simp only [coeffs,coords,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
      Fintype.card_fin,map_mul,map_prod]
    ring
  rw [e,mul_eq_zero,or_iff_right (pow_ne_zero d hu),map_eq_zero_iff r r.injective]
end Q473Plus.Effect.Atlas.Query
