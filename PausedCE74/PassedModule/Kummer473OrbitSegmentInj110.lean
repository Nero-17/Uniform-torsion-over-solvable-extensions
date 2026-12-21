import Kummer473MarkedSheets106
namespace Q473.Kummer473
open AlgebraicGeometry Finset
open scoped Classical
variable {S : Type} (loop : Equiv.Perm S)

theorem orbitSegmentInj110 (a : S) (e : ℕ)
    (minimal : ∀ m : ℕ, 0 < m → m < e → (loop ^ m) a ≠ a) :
    Function.Injective (fun i : Fin e => (loop ^ i.val) a) := by
  have sep (i j : ℕ) (h : i < j) (hj : j < e) (eq : (loop ^ i) a = (loop ^ j) a) :
      False := by
    apply minimal (j-i) (by omega) (by omega)
    apply (loop ^ i).injective
    change (loop ^ i * loop ^ (j-i)) a = (loop ^ i) a
    rw [← pow_add, Nat.add_sub_of_le h.le]
    exact eq.symm
  intro i j hij
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact (sep _ _ h j.isLt hij).elim
  · exact h
  · exact (sep _ _ h i.isLt hij.symm).elim

end Q473.Kummer473
