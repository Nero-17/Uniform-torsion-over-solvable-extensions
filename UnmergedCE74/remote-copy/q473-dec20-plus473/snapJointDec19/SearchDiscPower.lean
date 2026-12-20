import SearchAbsolute
import Mathlib.RingTheory.Discriminant

namespace Q473Plus.Effect.FiniteProof
open Polynomial
set_option synthInstance.maxSize 4500
variable (i : ℕ) (h : absoluteAccept i = true)

noncomputable def absolutePower (i : ℕ) (h : absoluteAccept i = true) : PowerBasis ℚ (AdjoinRoot (absoluteRational i)) :=
  AdjoinRoot.powerBasis ((absoluteAccept_spec i).mp h).2.ne_zero

theorem absolutePower_dim : (absolutePower i h).dim = (absolutePolynomial i).natDegree := by
  rw [absolutePower,AdjoinRoot.powerBasis_dim,absoluteRational,
    ((absoluteAccept_spec i).mp h).1.natDegree_map]

theorem absolutePower_integral :
    IsIntegral ℤ (AdjoinRoot.root (absoluteRational i)) ∧
      ∀ k, IsIntegral ℤ ((absolutePower i h).basis k) := by
  have hr : IsIntegral ℤ (AdjoinRoot.root (absoluteRational i)) := by
    refine ⟨absolutePolynomial i,((absoluteAccept_spec i).mp h).1,?_⟩
    change aeval (AdjoinRoot.root (absoluteRational i)) (absolutePolynomial i) = 0
    rw [← Polynomial.aeval_map_algebraMap ℚ]
    change aeval (AdjoinRoot.root (absoluteRational i)) (absoluteRational i) = 0
    rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  refine ⟨hr,fun k => ?_⟩
  rw [(absolutePower i h).basis_eq_pow]
  exact hr.pow _

theorem absolutePower_discr :
    letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp h).2⟩
    letI := absoluteNumberField i h
    Algebra.discr ℚ (absolutePower i h).basis =
      (-1 : ℚ) ^ ((absolutePolynomial i).natDegree * ((absolutePolynomial i).natDegree - 1) / 2) *
      Algebra.norm ℚ (aeval (AdjoinRoot.root (absoluteRational i)) (absoluteRational i).derivative) := by
  letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp h).2⟩
  letI := absoluteNumberField i h
  have hm : (absoluteRational i).Monic :=
    ((absoluteAccept_spec i).mp h).1.map (algebraMap ℤ ℚ)
  have hp : minpoly ℚ (absolutePower i h).gen = absoluteRational i :=
    AdjoinRoot.minpoly_powerBasis_gen_of_monic hm ((absoluteAccept_spec i).mp h).2.ne_zero
  refine (Algebra.discr_powerBasis_eq_norm ℚ (absolutePower i h)).trans ?_
  have hd : Module.finrank ℚ (AdjoinRoot (absoluteRational i)) = (absolutePolynomial i).natDegree :=
    (absolutePower i h).finrank.trans (absolutePower_dim i h)
  erw [hp,hd] <;> rfl

#print axioms absolutePower_dim
#print axioms absolutePower_integral
#print axioms absolutePower_discr
end Q473Plus.Effect.FiniteProof
