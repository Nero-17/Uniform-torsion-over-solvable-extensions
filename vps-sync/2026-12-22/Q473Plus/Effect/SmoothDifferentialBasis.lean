import Mathlib

namespace Q473Plus.Effect.Degree
open KaehlerDifferential

theorem smooth_differential_basis {k K : Type} [Field k] [Field K] [Algebra k K]
    (A : Subring K) [Algebra k A] [IsScalarTower k A K] [IsFractionRing A K]
    {r : ℕ} (b : Module.Basis (Fin r) A (KaehlerDifferential k A)) :
    ∃ B : Module.Basis (Fin r) K (KaehlerDifferential k K),
      ∀ j (x : K), x ∈ A → B.coord j (D k K x) ∈ A := by
  letI : Algebra.FormallyEtale A K :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  let B := (b.baseChange K).map (tensorKaehlerEquivOfFormallyEtale k A K)
  have image (i : Fin r) : KaehlerDifferential.map k k A K (b i) = B i := by
    unfold B
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
      tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul]
  refine ⟨B, fun j x hx => ?_⟩
  have coord : ((B.coord j).restrictScalars A).comp (KaehlerDifferential.map k k A K) =
      (Algebra.linearMap A K).comp (b.coord j) := by
    apply b.ext
    intro i
    by_cases h : i = j
    · subst i
      simp [image, Module.Basis.coord_apply]
    · simp [image, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply,
        h, Ne.symm h]
  have eq := LinearMap.congr_fun coord (D k A ⟨x,hx⟩)
  change B.coord j (KaehlerDifferential.map k k A K (D k A ⟨x,hx⟩)) =
    algebraMap A K (b.coord j (D k A ⟨x,hx⟩)) at eq
  rw [KaehlerDifferential.map_D] at eq
  change B.coord j (D k K (algebraMap A K ⟨x,hx⟩)) ∈ A
  rw [eq]
  exact (b.coord j (D k A ⟨x,hx⟩)).property

end Q473Plus.Effect.Degree

