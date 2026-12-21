import CadPolarFrameSections

open Q473Plus.Effect.KernelPoint Q473.Main Q473.Fields Q473.Variety
  Q473.ModelBridge Q473.DepthBridge Matrix CategoryTheory

namespace Q473Plus.Cad

variable {K : Type} [Field K] [NumberField K] {m : ℕ}
local notation "V₃" => (Fin (2*m) → ZMod 3)

theorem polar_source_difference2970 (A B : AbelianVariety K)
    (a : V₃ ≃+ sections A 3 1 (geometricSpec K))
    (b : V₃ ≃+ sections B 3 1 (geometricSpec K))
    (g : V₃ ≃+ V₃)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
    (χ ψ : V₃ → V₃)
    (ha : ∀ i, a (χ i) =
      (specAction σ ≫ (show geometricSpec K ⟶ torsionScheme A 3 1 from a i)))
    (hb : ∀ i, b (ψ i) =
      (specAction σ ≫ (show geometricSpec K ⟶ torsionScheme B 3 1 from b i)))
    (inter : ∀ i, ψ (g i) = g (χ i))
    (onto : Function.Surjective χ)
    (conj : sections A 3 1 (geometricSpec K) ≃+ sections B 3 1 (geometricSpec K))
    (hc : ∀ x : sections A 3 1 (geometricSpec K),
      conj (specAction σ ≫ (show geometricSpec K ⟶ torsionScheme A 3 1 from x)) =
      (specAction σ ≫ (show geometricSpec K ⟶ torsionScheme B 3 1 from
        (a.symm.trans (g.trans b)) x))) :
    ∀ x, (conj.trans (a.symm.trans (g.trans b)).symm) x = x := by
  intro x
  obtain ⟨i, rfl⟩ := a.surjective x
  obtain ⟨j, rfl⟩ := onto i
  have eq := (hc (a j)).trans
    (polar_frame_sections2970 A B a b g σ χ ψ ha hb inter (a j)).symm
  rw [← ha j] at eq
  change (a.symm.trans (g.trans b)).symm (conj (a (χ j))) = a (χ j)
  rw [eq, AddEquiv.symm_apply_apply]

end Q473Plus.Cad
