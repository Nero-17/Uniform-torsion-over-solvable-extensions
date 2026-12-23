import Mathlib

namespace Q473.SecondSpan839
open QuadraticAlgebra
variable {p : ℕ} [Fact p.Prime] {D : ℤ_[p]}
local notation "O" => QuadraticAlgebra ℤ_[p] D 0

def multiples (D : ℤ_[p]) (a : ℤ_[p]) : Submodule ℤ_[p] (QuadraticAlgebra ℤ_[p] D 0) where
  carrier := {x | ∃ y, a • y = x}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y, smul_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨x,rfl⟩
    exact ⟨c • x, smul_comm _ _ _⟩

def lattice (D : ℤ_[p]) (a : ℤ_[p]) : Submodule ℤ_[p] (QuadraticAlgebra ℤ_[p] D 0) where
  carrier := {x | a ∣ x.im}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change a ∣ (x + y).im
    simpa using dvd_add (show a ∣ x.im from hx) (show a ∣ y.im from hy)
  smul_mem' := by
    intro c x hx
    change a ∣ (c • x).im
    simpa [smul_eq_mul] using dvd_mul_of_dvd_right (show a ∣ x.im from hx) c

theorem secondspan (L : ℕ) (v : (O)ˣ) [Decidable (v = 1)]
    (hv : v = 1 ∨ IsUnit v.val.im) :
    Submodule.span ℤ_[p] ({1, (p : ℤ_[p]) ^ L • v.val} : Set O) ⊔
      multiples D ((p : ℤ_[p]) ^ (2*L)) =
    lattice D ((p : ℤ_[p]) ^ (if v = 1 then 2*L else L)) := by
  let a := (p : ℤ_[p]) ^ L
  let b := (p : ℤ_[p]) ^ (2*L)
  let d := (p : ℤ_[p]) ^ (if v = 1 then 2*L else L)
  let M := Submodule.span ℤ_[p] ({1, a • v.val} : Set O) ⊔ multiples D b
  have db : d ∣ b := by
    apply pow_dvd_pow
    split <;> omega
  apply le_antisymm
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro x (rfl | hx)
      · change d ∣ (1 : O).im
        simp
      · have he : x = a • v.val := hx
        rw [he]
        change d ∣ (a • v.val).im
        by_cases h : v = 1
        · simp [h]
        · simp [d, h, a, smul_eq_mul]
    · intro x hx
      obtain ⟨y,rfl⟩ := (show ∃ y : O, b • y = x from hx)
      change d ∣ (b • y).im
      simpa [smul_eq_mul] using dvd_mul_of_dvd_left db y.im
  · have incl : Submodule.span ℤ_[p] ({1, a • v.val} : Set O) ≤ M := le_sup_left
    have one : (1 : O) ∈ M := incl (Submodule.subset_span (by simp))
    have gen : a • v.val ∈ M := incl (Submodule.subset_span (by simp))
    intro x hx
    obtain ⟨c,hc⟩ := (show d ∣ x.im from hx)
    suffices ∃ y ∈ M, y.im = x.im by
      obtain ⟨y,hy,he⟩ := this
      have eq : x = (x.re - y.re) • (1 : O) + y := by
        ext <;> simp [he]
      rw [eq]
      exact M.add_mem (M.smul_mem _ one) hy
    by_cases h : v = 1
    · have hd : d = b := by simp [d,b,h]
      refine ⟨b • (c • (QuadraticAlgebra.omega : O)), ?_, ?_⟩
      · apply (show multiples D b ≤ M from le_sup_right)
        exact ⟨_,rfl⟩
      · simp [hc, hd, smul_eq_mul]
    · have hd : d = a := by simp [d,a,h]
      obtain ⟨u,hu⟩ := (show v.val.im ∣ c from (hv.resolve_left h).dvd)
      refine ⟨u • (a • v.val), M.smul_mem _ gen, ?_⟩
      rw [hc, hd, hu]
      simp [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]

end Q473.SecondSpan839
