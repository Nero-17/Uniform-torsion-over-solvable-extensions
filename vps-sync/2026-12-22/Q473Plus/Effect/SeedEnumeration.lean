import Q473Plus.Effect.CommonSeed
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Polynomial
variable (K : Type) [Field K] [Encodable K] [DecidableEq K]
def seedPolynomial (i : ℕ) : K[X] :=
  AddMonoidAlgebra.ofCoeff ((Encodable.decode (α := ℕ →₀ K) i).getD 0)
theorem seedPolynomial_hit (p : K[X]) :
    seedPolynomial K (Encodable.encode p.coeff) = p := by
  unfold seedPolynomial
  rw [Encodable.encodek]
  rfl
noncomputable def seedExtension (i : ℕ) : IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K {x | x ∈ (seedPolynomial K i).aroots (AlgebraicClosure K)}
theorem seedExtension_finite (i : ℕ) : FiniteDimensional K (seedExtension K i) := by
  classical
  let r := (seedPolynomial K i).aroots (AlgebraicClosure K)
  have : Finite {x | x ∈ r} :=
    (show Set.Finite {x | x ∈ r} from by simpa using r.toFinset.finite_toSet).to_subtype
  exact IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
theorem seedExtension_hit {ι : Type} [Finite ι] (c : ι → AlgebraicClosure K) :
    ∃ i, ∀ j, c j ∈ seedExtension K i := by
  classical
  letI := Fintype.ofFinite ι
  let p := ∏ j, minpoly K (c j)
  have hn : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    minpoly.ne_zero (Algebra.IsIntegral.isIntegral (c j))
  refine ⟨Encodable.encode p.coeff,fun j => IntermediateField.subset_adjoin K _ ?_⟩
  change c j ∈ (seedPolynomial K (Encodable.encode p.coeff)).aroots (AlgebraicClosure K)
  rw [seedPolynomial_hit,Polynomial.mem_aroots]
  refine ⟨hn,?_⟩
  unfold p
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (minpoly.aeval K (c j))
#print axioms seedExtension_finite
#print axioms seedExtension_hit
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
