import Mathlib

namespace Q473.CE74.FirstSpan
open QuadraticAlgebra
open scoped Pointwise
noncomputable section

variable {R : Type*} [CommRing R] {D : R}
local notation "A" => QuadraticAlgebra R D 0

def imDiv (D q : R) : Submodule R (QuadraticAlgebra R D 0) where
  carrier := {x | q ∣ x.im}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change q ∣ (x + y).im
    simpa using (dvd_add (show q ∣ x.im from hx) (show q ∣ y.im from hy))
  smul_mem' := by
    intro c x hx
    change q ∣ (c • x).im
    simpa [smul_eq_mul] using dvd_mul_of_dvd_right (show q ∣ x.im from hx) c

theorem first_span (p : R) (L : ℕ) (v : Aˣ) :
    Submodule.span R ({1, (p ^ L) • (v : A), (p ^ L) • (omega * (v : A))} : Set A) ⊔
      (p ^ (2 * L)) • (⊤ : Submodule R A) = imDiv D (p ^ L) := by
  let q := p ^ L
  let M := Submodule.span R ({1, q • (v : A), q • (omega * (v : A))} : Set A)
  have mul_mem (x : A) : q • x ∈ imDiv D q := by
    change q ∣ (q • x).im
    simp [smul_eq_mul]
  apply le_antisymm
  · apply sup_le
    · apply Submodule.span_le.mpr
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · change q ∣ (1 : A).im
        simp
      · exact mul_mem _
      · exact mul_mem _
    · intro x hx
      obtain ⟨y, _, rfl⟩ := hx
      change (p ^ (2 * L)) • y ∈ imDiv D q
      rw [two_mul, pow_add, mul_smul]
      exact mul_mem _
  · refine le_trans ?_ (le_sup_left : M ≤ M ⊔ (p ^ (2 * L)) • (⊤ : Submodule R A))
    have h1 : (1 : A) ∈ M := Submodule.subset_span (by simp)
    have hv : q • (v : A) ∈ M := Submodule.subset_span (by simp)
    have hwv : q • (omega * (v : A)) ∈ M := Submodule.subset_span (by simp)
    have hall (z : A) : q • (z * (v : A)) ∈ M := by
      have he := congrArg (fun t : A => t * (v : A)) (re_smul_add_im_smul z)
      change (z.re • (1 : A) + z.im • omega) * (v : A) = z * (v : A) at he
      rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc] at he
      rw [← he, smul_add, smul_comm q z.re, smul_comm q z.im]
      exact M.add_mem (M.smul_mem _ hv) (M.smul_mem _ hwv)
    have hw : q • (omega : A) ∈ M := by
      have h := hall (omega * (↑(v⁻¹) : A))
      rw [_root_.mul_assoc (omega : A) (↑(v⁻¹) : A) (v : A), Units.inv_mul, mul_one] at h
      exact h
    intro x hx
    obtain ⟨c, hc⟩ := (show q ∣ x.im from hx)
    have he := re_smul_add_im_smul x
    rw [hc, mul_comm q c, mul_smul] at he
    rw [← he]
    exact M.add_mem (M.smul_mem x.re h1) (M.smul_mem c hw)

end
end Q473.CE74.FirstSpan
