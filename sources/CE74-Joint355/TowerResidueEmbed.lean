import TowerChartMap
import Mathlib.LinearAlgebra.Basis.VectorSpace

set_option synthInstance.maxHeartbeats 450000
set_option maxHeartbeats 2400000
namespace Q473Plus.Cad.LocalCoefficients

variable {k K P U : Type} [Field k] [Field K] [Algebra k K]
    [AddCommGroup P] [Module k P] [AddCommGroup U] [Module k U]

/-- Restriction to a hyperplane detects the local residue tuple.
A splitting of the residue map need not be compatible with multiplication. -/
theorem residue_embedding (D : LocalCoefficients k K P)
    (restrict : P →ₗ[k] U)
    (divisible : ∀ z, restrict z = 0 → ∀ i j, D.h i j ∣ D.a i j z) :
    ∃ f : LinearMap.range D.residues →ₗ[k] U, Function.Injective f := by
  have surj : Function.Surjective D.res := by
    rintro ⟨w, z, hz⟩
    exact ⟨z, Subtype.ext hz⟩
  classical
  let b := Module.Basis.ofVectorSpace k (LinearMap.range D.residues)
  choose lift hlift using fun i => surj (b i)
  let s := b.constr k lift
  have hs : D.res.comp s = LinearMap.id := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply, s, Module.Basis.constr_basis, LinearMap.id_apply]
    exact hlift i
  refine ⟨restrict.comp s, ?_⟩
  intro x y h
  have hz : restrict (s x - s y) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact h
  have hr : D.residues (s x - s y) = 0 := by
    funext i j
    exact (Ideal.Quotient.eq_zero_iff_mem).2
      (Ideal.mem_span_singleton.mpr (divisible _ hz i j))
  have he : D.res (s x - s y) = 0 := Subtype.ext hr
  rw [map_sub, sub_eq_zero] at he
  change (D.res.comp s) x = (D.res.comp s) y at he
  rw [hs] at he
  exact he

end Q473Plus.Cad.LocalCoefficients


