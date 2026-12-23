import Mathlib

namespace Q473.CE74.Order2106
open MvPolynomial

variable {σ R : Type*} [CommRing R] (I : Ideal R) (x y : σ → R)

theorem eval_diff {N : ℕ} (h : ∀ i, x i - y i ∈ I ^ N)
    (f : MvPolynomial σ ℤ) :
    aeval x f - aeval y f ∈ I ^ N := by
  let q := Ideal.Quotient.mk (I ^ N)
  have he (i : σ) : q (x i) = q (y i) := Ideal.Quotient.eq.mpr (h i)
  apply Ideal.Quotient.eq.mp
  change q (aeval x f) = q (aeval y f)
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, aeval_X, hf, he]

-- The preceding eval_diff is from the signed s08_2106_f_order.
end Q473.CE74.Order2106

namespace Q473.CE74.QuadChange2106
open MvPolynomial

structure Term (σ ι : Type*) where
  coeff : MvPolynomial σ ℤ
  left : Option ι
  right : Option ι

variable {σ ι R K : Type*} [CommRing R] [CommRing K]

def coord (w : ι → K) : Option ι → K
  | none => 1
  | some i => w i

noncomputable def value (φ : R →+* K) (x : σ → R) (w : ι → K)
    (P : List (Term σ ι)) : K :=
  (P.map fun q => φ (aeval x q.coeff) * coord w q.left * coord w q.right).sum

theorem change {α β γ : Type*} (I : Ideal R) (x y : σ → R)
    (φ : R →+* K) (F : ℤ → AddSubgroup K) (w : ι → K)
    (c t : ℕ) (s : ℤ) (hs : 1 ≤ s)
    (down : Antitone F) (one : (1 : K) ∈ F 0)
    (mul : ∀ {i j : ℤ} {a b : K}, a ∈ F i → b ∈ F j → a*b ∈ F (i+j))
    (hw : ∀ i, w i ∈ F (-s))
    (xy : ∀ i, x i - y i ∈ I ^ (20*c*(t+1)))
    (image : ∀ a ∈ I ^ (20*c*(t+1)), φ a ∈ F (↑(20*c*(t+1) : ℕ)))
    (L : α → List (Term σ ι)) (Rhs : β → List (Term σ ι)) (H : γ → List (Term σ ι)) :
    let N : ℤ := ↑(20*c*(t+1) : ℕ)
    (∀ i, value φ x w (L i) - value φ y w (L i) ∈ F (N-2*s)) ∧
    (∀ i, value φ x w (Rhs i) - value φ y w (Rhs i) ∈ F (N-2*s)) ∧
    (∀ i, value φ x w (H i) - value φ y w (H i) ∈ F (N-2*s)) := by
  let N : ℤ := ↑(20*c*(t+1) : ℕ)
  have hc : ∀ j, coord w j ∈ F (-s) := by
    rintro (_ | i)
    · exact down (show -s ≤ 0 by omega) one
    · exact hw i
  have bound (P : List (Term σ ι)) :
      value φ x w P - value φ y w P ∈ F (N-2*s) := by
    induction P with
    | nil => simp [value]
    | cons q qs ih =>
      have hd : φ (aeval x q.coeff) - φ (aeval y q.coeff) ∈ F N := by
        rw [← map_sub]
        exact image _ (Order2106.eval_diff I x y xy q.coeff)
      have ht := mul (mul hd (hc q.left)) (hc q.right)
      rw [show N + -s + -s = N-2*s by omega, sub_mul, sub_mul] at ht
      unfold value at ih ⊢
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, add_sub_add_comm]
      exact (F (N-2*s)).add_mem ht ih
  exact ⟨fun i => bound (L i), fun i => bound (Rhs i), fun i => bound (H i)⟩

end Q473.CE74.QuadChange2106
#print axioms Q473.CE74.QuadChange2106.change
