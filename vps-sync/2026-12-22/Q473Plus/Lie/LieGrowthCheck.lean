import Mathlib

namespace Q473Plus.Lie.Sharp
open Matrix
open scoped commutatorElement
variable {R G : Type*} [CommRing R] [Group G]
    {m : ℕ} (ρ : G →* Matrix (Fin m) (Fin m) R)

def congruence (r : R) : Subgroup G where
  carrier := {g | ∃ X, ρ g = 1 + r • X}
  one_mem' := ⟨0,by simp⟩
  mul_mem' := by
    rintro g h ⟨X,hx⟩ ⟨Y,hy⟩
    refine ⟨X * ρ h + Y,?_⟩
    rw [map_mul,hx,add_mul,one_mul,smul_mul_assoc,smul_add,hy]
    abel
  inv_mem' := by
    rintro g ⟨X,hx⟩
    refine ⟨-(ρ g⁻¹ * X),?_⟩
    have h : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
    rw [hx,mul_add,mul_one,mul_smul_comm] at h
    rw [smul_neg,← sub_eq_add_neg]
    exact eq_sub_of_add_eq h

theorem square_congruence (r : R) :
    ⁅congruence ρ r,congruence ρ r⁆ ≤ congruence ρ (r*r) := by
  apply Subgroup.commutator_le.mpr
  rintro g ⟨X,hx⟩ h ⟨Y,hy⟩
  have e : ρ (g*h) = ρ (h*g) + (r*r) • (X*Y - Y*X) := by
    rw [map_mul,map_mul,hx,hy]
    simp only [add_mul,mul_add,mul_one,one_mul,smul_mul_assoc,mul_smul_comm,
      smul_add,smul_sub,mul_smul]
    abel
  refine ⟨(X*Y-Y*X)*ρ (h*g)⁻¹,?_⟩
  rw [show ⁅g,h⁆ = (g*h)*(h*g)⁻¹ by simp [commutatorElement_def,mul_assoc],
    map_mul,e,add_mul,smul_mul_assoc,← map_mul,mul_inv_cancel,map_one]

theorem depth (p : R) (r h : ℕ) (start : ∀ g, g ∈ congruence ρ (p^r)) :
    Subgroup.derivedSeries G h ≤ congruence ρ (p^(r*2^h)) := by
  induction h with
  | zero =>
    intro g _
    simpa using start g
  | succ h ih =>
    rw [Subgroup.derivedSeries_succ,pow_succ,← Nat.mul_assoc,Nat.mul_two,pow_add]
    exact (Subgroup.commutator_mono ih ih).trans (square_congruence ρ _)

theorem fixes (p : R) (r h : ℕ) (start : ∀ g, g ∈ congruence ρ (p^r))
    (v : Fin m → R) (g : G) (hg : g ∈ Subgroup.derivedSeries G h) (j : Fin m) :
    p^(r*2^h) ∣ (ρ g *ᵥ v - v) j := by
  obtain ⟨X,hX⟩ := depth ρ p r h start hg
  refine ⟨(X *ᵥ v) j,?_⟩
  rw [hX,add_mulVec,one_mulVec,smul_mulVec,add_sub_cancel_left]
  rfl

theorem no_lifts [IsDomain R] (p : R) (hp : ¬ IsUnit p) (hn : p ≠ 0)
    (r : ℕ) (hm : 2 ≤ m) (v : Fin m → R) (j : Fin m) (unit : IsUnit (v j))
    (lift : ∀ i : Fin m, i ≠ j → ∃ a x y : R,
      v i + p^r * (v j + p*x) = a * v i ∧ v j + p^r * (p*y) = a * v j) : False := by
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  obtain ⟨i,hij⟩ := exists_ne j
  obtain ⟨a,x,y,hx,hy⟩ := lift i hij
  have e : p^r * (v j * v j) = p^r * (p * (y * v i - x * v j)) := by
    linear_combination v j * hx - v i * hy
  exact hp (isUnit_of_dvd_unit ⟨_,mul_left_cancel₀ (pow_ne_zero r hn) e⟩ (unit.mul unit))
theorem no_matrix_lifts [IsDomain R] (p : R) (hp : ¬ IsUnit p) (hn : p ≠ 0)
    (r : ℕ) (hm : 2 ≤ m) (v : Fin m → R) (j : Fin m) (unit : IsUnit (v j))
    (lift : ∀ i : Fin m, i ≠ j → ∃ (a : R) (X : Matrix (Fin m) (Fin m) R),
      (1 + p^r • (Matrix.single i j 1 + p • X)) *ᵥ v = a • v) : False := by
  apply no_lifts p hp hn r hm v j unit
  intro i hi
  obtain ⟨a,X,h⟩ := lift i hi
  refine ⟨a,(X *ᵥ v) i,(X *ᵥ v) j,?_⟩
  rw [add_mulVec,one_mulVec,smul_mulVec,add_mulVec,smul_mulVec] at h
  constructor
  · simpa [Matrix.mulVec,dotProduct,Matrix.single_apply,mul_add] using congrFun h i
  · simpa [Matrix.mulVec,dotProduct,Matrix.single_apply,Ne.symm hi,hi] using congrFun h j
end Q473Plus.Lie.Sharp
