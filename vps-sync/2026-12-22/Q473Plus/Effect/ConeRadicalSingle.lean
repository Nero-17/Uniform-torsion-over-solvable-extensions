import Q473Plus.Effect.TripleTransform
import Q473Plus.Effect.SymImageTransform
import Q473Plus.Effect.DivisorEquation

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {r p l : ℕ}

theorem cone_radical_single (c : R → k) (one : R)
    (a : Fin l → Formula (R ⊕ Fin p) (Fin 1 × Fin r))
    (x y : Fin p → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω))
    (eq : coneIdeal c a y = Ideal.map (framePull 1 f).toRingHom (coneIdeal c a x)) :
    Ideal.map (symPull f).toRingHom (equations (familyCoeff c x)
      (fun i => (a i).recode Formula.coeff (fun j => .var j.2))) ≤
    (equations (familyCoeff c y)
      (fun i => (a i).recode Formula.coeff (fun j => .var j.2))).radical := by
  let b : Fin l → Formula (R ⊕ Fin p) (Fin r) :=
    fun i => (a i).recode Formula.coeff (fun j => .var j.2)
  have test (u : Fin p → Ω) (v : Fin r → Ω) :
      holds c (coneQuery one a) (Sum.elim u (fun j => v j.2)) ↔
      v ∈ zeroLocus Ω (equations (familyCoeff c u) b) := by
    rw [coneQuery, holds, matrixAll_spec, equations, zeroLocus_span]
    simp only [Set.mem_setOf_eq, Set.forall_mem_range]
    apply forall_congr'
    intro i
    unfold b
    rw [Test.holds, Formula.recode_eval (familyCoeff c u) c _ _ _ (by
      intro t; cases t <;> simp [familyCoeff, Formula.poly])]
    rw [Formula.recode_eval (familyCoeff c u) (familyCoeff c u) Formula.coeff
      (fun j : Fin 1 × Fin r => .var j.2) v (by intro t; simp [Formula.poly])]
    simp [Formula.poly]
  rw [Ideal.map_le_iff_le_comap]
  intro P hP
  change symPull f P ∈ (equations (familyCoeff c y) b).radical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω)]
  apply mem_vanishingIdeal_iff.mpr
  intro z hz
  rw [symPull_eval]
  have h := cone_transform_points c one a x y f eq (f.symm z)
  rw [f.apply_symm_apply, test, test] at h
  exact (mem_zeroLocus_iff.mp (h.mp hz)) P hP

end Q473Plus.Effect.Atlas.Query

