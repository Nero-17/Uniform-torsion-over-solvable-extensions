import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Data.Matrix.Mul

namespace Q473Plus.Exact.Pair2316B

variable {R S O I J : Type*} [CommRing R] [CommRing S]
  [AddCommGroup O] [Module R O] [Fintype I] [Fintype J]

/-- The integral basis, applied separately to each entry, with the
basis index on the outside. -/
noncomputable def blocks (b : Module.Basis J R O) :
    (I → O) ≃ₗ[R] (J → I → R) where
  toFun x j i := b.equivFun (x i) j
  invFun y i := b.equivFun.symm (fun j => y j i)
  left_inv x := by
    funext i
    exact b.equivFun.symm_apply_apply (x i)
  right_inv y := by
    funext j i
    exact congrFun (b.equivFun.apply_symm_apply (fun k => y k i)) j
  map_add' x y := by
    funext j i
    simp
  map_smul' a x := by
    funext j i
    simp

/-- Scalar extension of the integral matrix action. -/
def extended (A : Matrix I I R) (x : I → O) (i : I) : O :=
  ∑ k, A i k • x k

variable (q : R →+* S) (b : Module.Basis J R O)

/-- Use the residue homomorphism modulo ℓ^n for q. -/
noncomputable def reduce (x : I → O) (j : J) (i : I) : S :=
  q (blocks b x j i)

def residue (A : Matrix I I R) : Matrix I I S :=
  Matrix.of fun i k => q (A i k)

def diagonal (A : Matrix I I S) (x : J → I → S) (j : J) : I → S :=
  A.mulVec (x j)

theorem reduce_extended (A : Matrix I I R) (x : I → O) :
    reduce q b (extended A x) = diagonal (residue q A) (reduce q b x) := by
  funext j i
  change q (b.equivFun (∑ k, A i k • x k) j) =
    ∑ k, q (A i k) * q (b.equivFun (x k) j)
  simp only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]

/-- Equality of the reduced images transfers stability even for additive
subgroups which need not be submodules. -/
theorem stable_of_same_image (U C : Set (Matrix I I R))
    (same : residue q '' U = residue q '' C)
    (H : AddSubgroup (J → I → S))
    (stable : ∀ A ∈ C, ∀ x ∈ H, diagonal (residue q A) x ∈ H) :
    ∀ A ∈ U, ∀ x ∈ H, diagonal (residue q A) x ∈ H := by
  intro A hA x hx
  have ha : residue q A ∈ residue q '' C := by
    rw [← same]
    exact ⟨A, hA, rfl⟩
  obtain ⟨B, hB, e⟩ := ha
  rw [← e]
  exact stable B hB x hx

/-- In particular the reduction of any invariant integral subgroup
(such as the intersection of the line with the lattice) is U-stable. -/
theorem stable_reduction (U C : Set (Matrix I I R))
    (same : residue q '' U = residue q '' C)
    (H : AddSubgroup (I → O))
    (stable : ∀ A ∈ C, ∀ x ∈ H, extended A x ∈ H) :
    ∀ A ∈ U, ∀ y ∈ reduce q b '' (H : Set (I → O)),
      diagonal (residue q A) y ∈ reduce q b '' (H : Set (I → O)) := by
  rintro A hA _ ⟨x, hx, rfl⟩
  have ha : residue q A ∈ residue q '' C := by
    rw [← same]
    exact ⟨A, hA, rfl⟩
  obtain ⟨B, hB, e⟩ := ha
  exact ⟨extended B x, stable B hB x hx, (reduce_extended q b B x).trans
    (congrArg (fun D => diagonal D (reduce q b x)) e)⟩

end Q473Plus.Exact.Pair2316B
