import Q473Plus.Effect.HyperplaneQuery
import Mathlib.RingTheory.MvPolynomial.Homogeneous

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {Ω : Type} [Field Ω] {r l : ℕ}

theorem chart_scaled_eval {B : Type*} [CommRing B]
    (π : MvPolynomial (Fin r) Ω →+* B) (v : Fin r → MvPolynomial (Fin r) Ω)
    (u : B) (p : MvPolynomial (Fin r) Ω) {d : ℕ} (hp : p.IsHomogeneous d) :
    eval₂Hom (π.comp C) (u • (π ∘ v)) p = u ^ d * π (aeval v p) := by
  have eq : eval₂Hom (π.comp C) (π ∘ v) = π.comp (aeval v).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [eval₂Hom_C]
      change π (C a) = π (aeval v (C a))
      rw [aeval_C]
      rfl
    · intro i
      change eval₂Hom (π.comp C) (π ∘ v) (X i) = π (aeval v (X i))
      rw [eval₂Hom_X', aeval_X] <;> rfl
  change _ = u ^ d * (π.comp (aeval v).toRingHom) p
  rw [← eq]
  change p.eval₂ (π.comp C) (u • (π ∘ v)) = u ^ d * p.eval₂ (π.comp C) (π ∘ v)
  rw [← eval_map, ← eval_map, (hp.map (π.comp C)).eval_smul] <;> rfl

theorem linear_cover_map {R : Type} (c : R → Ω) (one : R) (hc : c one = 1)
    (a : Fin l → Formula R (Fin r)) (i : Fin r)
    (E : Ideal (MvPolynomial (Fin r) Ω)) (M : (Matrix (Fin r) (Fin r) Ω)ˣ)
    (hom : ∀ t, ∃ d, ((a t).poly c).IsHomogeneous d)
    (vanish : ∀ t, aeval (fun j => ∑ m, C (M.val j m) * X m) ((a t).poly c) ∈ E) :
    let D := equations c (normalizedEquations one a i)
    let v := fun j => ∑ m, C (M.val j m) * (X m : MvPolynomial (Fin r) Ω)
    let s := Ideal.Quotient.mk E (v i)
    let π := (algebraMap (MvPolynomial (Fin r) Ω ⧸ E) (Localization.Away s)).comp
      (Ideal.Quotient.mk E)
    ∃ (u : Localization.Away s) (φ : (MvPolynomial (Fin r) Ω ⧸ D) →+* Localization.Away s),
      u * π (v i) = 1 ∧
      ∀ p, φ (Ideal.Quotient.mk D p) = eval₂Hom (π.comp C) (u • (π ∘ v)) p := by
  intro D v s π
  have unit : IsUnit (π (v i)) := IsLocalization.Away.algebraMap_isUnit s
  obtain ⟨u, hu⟩ := unit.exists_left_inv
  let ψ := eval₂Hom (π.comp C) (u • (π ∘ v))
  have sub : D ≤ RingHom.ker ψ := by
    change equations c (normalizedEquations one a i) ≤ RingHom.ker ψ
    rw [equations, Ideal.span_le, Set.range_subset_iff]
    intro t
    apply RingHom.mem_ker.mpr
    cases t using Fin.cases with
    | zero =>
      simp only [normalizedEquations, Fin.cons_zero, Formula.poly, hc, map_one, map_sub]
      change eval₂Hom (π.comp C) (u • (π ∘ v)) (X i) - 1 = 0
      rw [eval₂Hom_X', sub_eq_zero]
      exact hu
    | succ t =>
      simp only [normalizedEquations, Fin.cons_succ]
      obtain ⟨d, hd⟩ := hom t
      change eval₂Hom (π.comp C) (u • (π ∘ v)) ((a t).poly c) = 0
      rw [chart_scaled_eval π v u _ hd]
      have hz : Ideal.Quotient.mk E (aeval v ((a t).poly c)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (vanish t)
      rw [show π (aeval v ((a t).poly c)) = 0 from by
        unfold π
        rw [RingHom.comp_apply, hz, map_zero], mul_zero]
  exact ⟨u, Ideal.Quotient.lift D ψ (fun _ h => RingHom.mem_ker.mp (sub h)), hu, fun _ => rfl⟩

end Q473Plus.Effect.Atlas.Query

