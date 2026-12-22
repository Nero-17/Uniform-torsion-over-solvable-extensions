import SearchEffective23Product
import SearchEffective23SectionSum
namespace Q473Plus.Effect.FiniteProof.RationalCode
open Primrec

def sectionLhs23 (u : ℕ → Code) (f : ℕ → ℕ → ℕ → Code) (r e d : ℕ) : Code :=
  total (fun i => mul (u i) (product23 (fun k => product23 (f i k) d) e)) r

theorem sectionLhs23_rec {α : Type} [Primcodable α]
    {u : α → ℕ → Code} {f : α → ℕ → ℕ → ℕ → Code}
    {r e d : α → ℕ} (hu : Primrec₂ u)
    (hf : Primrec₂ (fun a : (α × ℕ) × ℕ => f a.1.1 a.1.2 a.2))
    (hr : Primrec r) (he : Primrec e) (hd : Primrec d) :
    Primrec (fun a => sectionLhs23 (u a) (f a) (r a) (e a) (d a)) := by
  have inner : Primrec (fun a : (α × ℕ) × ℕ =>
      product23 (f a.1.1 a.1.2 a.2) (d a.1.1)) :=
    product23_rec (α := (α × ℕ) × ℕ) (f := fun a => f a.1.1 a.1.2 a.2)
      (n := fun a => d a.1.1) hf (hd.comp (fst.comp fst))
  have outer : Primrec (fun a : α × ℕ =>
      product23 (fun k => product23 (f a.1 a.2 k) (d a.1)) (e a.1)) :=
    product23_rec (α := α × ℕ)
      (f := fun a k => product23 (f a.1 a.2 k) (d a.1))
      (n := fun a => e a.1) inner.to₂ (he.comp fst)
  have term : Primrec (fun a : α × ℕ =>
      mul (u a.1 a.2) (product23 (fun k => product23 (f a.1 a.2 k) (d a.1)) (e a.1))) :=
    mul_rec.comp (hu.comp fst snd) outer
  exact total_rec (α := α) (n := r)
    (f := fun a i => mul (u a i) (product23 (fun k => product23 (f a i k) (d a)) (e a)))
    term.to₂ hr

theorem sectionLhs23_value {r e d l : ℕ}
    (num : Fin r ≃ (Fin e → Fin d → Fin l))
    (u : ℕ → Code) (f : ℕ → ℕ → ℕ → Code)
    (U : (Fin e → Fin d → Fin l) → ℚ) (X : Fin l → ℚ)
    (hu : ∀ i : Fin r, value (u i.val) = U (num i))
    (hf : ∀ (i : Fin r) (k : Fin e) (j : Fin d),
      value (f i.val k.val j.val) = X (num i k j)) :
    value (sectionLhs23 u f r e d) = ∑ w, U w * ∏ k, ∏ j, X (w k j) := by
  unfold sectionLhs23
  rw [value_total, ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv num
    (fun i : Fin r => value (mul (u i.val) (product23 (fun k => product23 (f i.val k) d) e)))
    (fun w : Fin e → Fin d → Fin l => U w * ∏ k, ∏ j, X (w k j)) ?_
  intro i
  rw [value_mul, hu i, value_product23, ← Fin.prod_univ_eq_prod_range]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  rw [value_product23, ← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_congr rfl (fun j _ => hf i k j)

#print axioms sectionLhs23_rec
#print axioms sectionLhs23_value
end Q473Plus.Effect.FiniteProof.RationalCode
