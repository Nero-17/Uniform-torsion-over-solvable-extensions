import Kummer473MarkedSheets106
namespace Q473.Kummer473
open AlgebraicGeometry Finset
open scoped Classical
variable {S : Type} (loop : Equiv.Perm S)

theorem orbitSegmentFixed110 (a : S) (e i : ℕ)
    (period : (loop ^ e) a = a) :
    (loop ^ e) ((loop ^ i) a) = (loop ^ i) a := by
  change (loop ^ e * loop ^ i) a = _
  rw [← pow_add, Nat.add_comm, pow_add]
  change (loop ^ i) ((loop ^ e) a) = _
  rw [period]

end Q473.Kummer473
