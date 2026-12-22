import Q473Plus.Effect.Formula

namespace Q473Plus.Effect.Atlas
open MvPolynomial
variable {I J k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

noncomputable def padGenerators (f : I → MvPolynomial J k) (degree : I → ℕ)
    (D : ℕ) (ij : I × J) : MvPolynomial J k :=
  f ij.1 * X ij.2 ^ (D - degree ij.1)

theorem padGenerators_homogeneous (f : I → MvPolynomial J k) (degree : I → ℕ)
    (D : ℕ) (hom : ∀ i, (f i).IsHomogeneous (degree i))
    (le : ∀ i, degree i ≤ D) (ij : I × J) :
    (padGenerators f degree D ij).IsHomogeneous D := by
  simpa only [padGenerators,Nat.add_sub_of_le (le ij.1)] using
    (hom ij.1).mul (isHomogeneous_X_pow ij.2 (D - degree ij.1))

theorem padGenerators_nonzero (f : I → MvPolynomial J k) (degree : I → ℕ)
    (D : ℕ) (x : J → Ω) (hx : x ≠ 0) :
    (∃ ij, aeval x (padGenerators f degree D ij) ≠ 0) ↔
      ∃ i, aeval x (f i) ≠ 0 := by
  constructor
  · rintro ⟨⟨i,j⟩,h⟩
    refine ⟨i,fun he => h ?_⟩
    simp [padGenerators,he]
  · rintro ⟨i,hi⟩
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra! h
      exact hx (funext h)
    refine ⟨(i,j),?_⟩
    simp only [padGenerators,map_mul,map_pow,aeval_X]
    exact mul_ne_zero hi (pow_ne_zero _ hj)

theorem padGenerators_open (f : I → MvPolynomial J k) (degree : I → ℕ)
    (D : ℕ) :
    (⋃ ij, {x : {v : J → Ω // v ≠ 0} | aeval x.val (padGenerators f degree D ij) ≠ 0}) =
    (⋃ i, {x : {v : J → Ω // v ≠ 0} | aeval x.val (f i) ≠ 0}) := by
  ext x
  simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
  exact padGenerators_nonzero f degree D x.val x.property

namespace Formula
variable {R : Type}

def padPower (one : R) (j : J) : ℕ → Formula R J
  | 0 => .coeff one
  | n+1 => .mul (padPower one j n) (.var j)

def pad (one : R) (f : I → Formula R J) (degree : I → ℕ) (D : ℕ) (ij : I × J) :
    Formula R J :=
  .mul (f ij.1) (padPower one ij.2 (D - degree ij.1))

theorem poly_padPower (c : R → k) (one : R) (hc : c one = 1) (j : J) (n : ℕ) :
    (padPower one j n).poly c = X j ^ n := by
  induction n with
  | zero => simp [padPower,poly,hc]
  | succ n ih => simp only [padPower,poly,ih,pow_succ]

theorem poly_pad (c : R → k) (one : R) (hc : c one = 1)
    (f : I → Formula R J) (degree : I → ℕ) (D : ℕ) (ij : I × J) :
    (pad one f degree D ij).poly c = padGenerators (fun i => (f i).poly c) degree D ij := by
  simp only [pad,poly,poly_padPower c one hc,padGenerators]

end Formula
end Q473Plus.Effect.Atlas
