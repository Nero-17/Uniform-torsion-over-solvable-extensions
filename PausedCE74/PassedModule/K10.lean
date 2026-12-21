import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace Q473Plus.Audit
open Matrix

theorem k10_lattice_image {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (a : R) (ha : B.det ∣ a) (x : ι → R) :
    a • x ∈ Set.range (fun y : ι → R => B *ᵥ y) := by
  obtain ⟨c, rfl⟩ := ha
  refine ⟨B.adjugate *ᵥ (c • x), ?_⟩
  change B *ᵥ (B.adjugate *ᵥ (c • x)) = (B.det * c) • x
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, mul_smul]

theorem k10_lattice_sandwich {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι R) (p : R) (a : ℕ) (ha : B.det ∣ p ^ (a / 2)) :
    Set.range (fun x : ι → R => p ^ (a / 2) • x) ⊆
      Set.range (fun y : ι → R => B *ᵥ y) := by
  rintro _ ⟨x, rfl⟩
  exact k10_lattice_image B _ ha x

end Q473Plus.Audit
