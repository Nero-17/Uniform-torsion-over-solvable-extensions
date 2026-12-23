import Mathlib

namespace Q473

theorem s06_1623a1_index {G : Type*} [AddCommGroup G]
    (L M : AddSubgroup G) (_hLM : L ≤ M) {j B : ℕ}
    (hidx : L.relIndex M = j) (hj : 0 < j) (hle : j ≤ B)
    {x : G} (hx : x ∈ M) :
    j • x ∈ L ∧ B.factorial • x ∈ L := by
  let H : AddSubgroup M := L.comap M.subtype
  let y : M := ⟨x, hx⟩
  have hc : Nat.card (M ⧸ H) = j := hidx
  have hm : j • y ∈ H := by
    apply (QuotientAddGroup.eq_zero_iff (j • y)).mp
    change QuotientAddGroup.mk' H (j • y) = 0
    rw [map_nsmul]
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    rw [← hc]
    exact addOrderOf_dvd_natCard _
  have h : j • x ∈ L := hm
  refine ⟨h, ?_⟩
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hj hle
  rw [hk, mul_nsmul]
  exact L.nsmul_mem h k

end Q473
