import SearchLeaf19Radical
import SearchLeaf19Recover

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Payload Degree
variable {K Ω J : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Finite J]

theorem affine_geometric_finite (A : Set (MvPolynomial J K))
    (dim : Ring.KrullDimLE 0 (MvPolynomial J K ⧸ Ideal.span A)) :
    Finite (points (MvPolynomial.map (algebraMap K Ω) '' A) Ω) := by
  classical
  letI := Fintype.ofFinite J
  letI : Module.Finite K (MvPolynomial J K ⧸ Ideal.span A) :=
    (Module.finite_iff_krullDimLE_zero K _).mpr dim
  obtain ⟨p,nz,cert⟩ := numericEliminants A
  let S := {x : J → Ω | ∀ q ∈ MvPolynomial.map (algebraMap K Ω) '' A, MvPolynomial.aeval x q = 0}
  refine (numericGrid (fun k => (p k).map (algebraMap K Ω))
    (fun k => Polynomial.map_ne_zero (nz k)) S ?_).1.to_subtype
  intro x hx k
  apply numericIdealRoot A (p k) k (cert k) x
  intro q hq
  have hz := hx _ ⟨q,hq,rfl⟩
  rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_map] at hz
  rw [MvPolynomial.aeval_def]
  simpa using hz

theorem affine_root_zero (E : List (MvPolynomial J K)) (d : ℕ)
    (dim : Ring.KrullDimLE 0 (MvPolynomial J K ⧸ Ideal.span {q | q ∈ E}))
    (a : Fin d → Ω) : Ring.KrullDimLE 0
      (MvPolynomial (Option (J × Fin d)) Ω ⧸
        Ideal.span (fibre_equations (rootEquations E d) (separableOpen K J d) a)) := by
  apply finite_dim_of_points
  apply finite_inverse_fibre
  exact finite_split_table E (affine_geometric_finite _ dim) a

#print axioms affine_root_zero
end Q473Plus.Effect.FiniteProof.Leaf19
