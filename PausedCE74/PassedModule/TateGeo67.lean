import TateGeo36

namespace Q473Plus
open Matrix

theorem left_kernel_to_right_inverse67 {R N : Type} [CommRing R] [Finite R]
    [Fintype N] [DecidableEq N] (m : Matrix N N R)
    (h : ∀ x : N → R, (∀ y, dotProduct x (m *ᵥ y) = 0) → x = 0) :
    ∃ b : Matrix N N R, m * b = 1 := by
  have hi : Function.Injective (fun x : N → R => x ᵥ* m) := by
    intro x y hxy
    change x ᵥ* m = y ᵥ* m at hxy
    apply sub_eq_zero.mp
    apply h
    intro z
    rw [Matrix.dotProduct_mulVec, Matrix.sub_vecMul, hxy, sub_self, zero_dotProduct]
  have hs := Finite.surjective_of_injective hi
  choose row hrow using fun i : N => hs (fun j => (1 : Matrix N N R) i j)
  let b : Matrix N N R := Matrix.of row
  have hl : b * m = 1 := by
    apply Matrix.ext
    intro i j
    exact congrFun (hrow i) j
  exact ⟨b, mul_eq_one_comm.mp hl⟩

theorem residue_unit67 {R N : Type} [CommRing R] [Finite R]
    [Fintype N] [DecidableEq N] (m : Matrix N N R)
    (h : ∀ x : N → R, (∀ y, dotProduct x (m *ᵥ y) = 0) → x = 0) :
    IsUnit m.det := by
  obtain ⟨b, hb⟩ := left_kernel_to_right_inverse67 m h
  have he : m.det * b.det = 1 := by rw [← Matrix.det_mul, hb, Matrix.det_one]
  exact ⟨⟨m.det, b.det, he, (mul_comm _ _).trans he⟩, rfl⟩

end Q473Plus
