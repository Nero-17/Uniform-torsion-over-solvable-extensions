import Mathlib

open FirstOrder FirstOrder.Language
namespace Q473.CE74.Witness991

theorem jointTransfer {k A C : Type*} [Field k] [Field A] [Field C]
    [Algebra k A] [Algebra k C] [Algebra.IsAlgebraic k A]
    [Language.ring.Structure A] [Language.ring.Structure C]
    {n : ℕ}
    (dominant smooth integral sections : Language.ring.BoundedFormula k n)
    (elementary : ∀ φ : Language.ring.Formula k,
      φ.Realize (algebraMap k C) ↔ φ.Realize (algebraMap k A))
    (w : Fin n → C)
    (hd : dominant.Realize (algebraMap k C) w)
    (hs : smooth.Realize (algebraMap k C) w)
    (hi : integral.Realize (algebraMap k C) w)
    (ht : sections.Realize (algebraMap k C) w) :
    ∃ F : IntermediateField k A, FiniteDimensional k F ∧
      ∃ v : Fin n → F,
        dominant.Realize (algebraMap k A) (fun i => (v i : A)) ∧
        smooth.Realize (algebraMap k A) (fun i => (v i : A)) ∧
        integral.Realize (algebraMap k A) (fun i => (v i : A)) ∧
        sections.Realize (algebraMap k A) (fun i => (v i : A)) := by
  have hw : (dominant ⊓ (smooth ⊓ (integral ⊓ sections))).exs.Realize (algebraMap k C) := by
    apply BoundedFormula.realize_exs.mpr
    exact ⟨w, BoundedFormula.realize_inf.mpr ⟨hd, BoundedFormula.realize_inf.mpr
      ⟨hs, BoundedFormula.realize_inf.mpr ⟨hi, ht⟩⟩⟩⟩
  obtain ⟨v, hv⟩ := BoundedFormula.realize_exs.mp ((elementary _).mp hw)
  simp only [BoundedFormula.realize_inf] at hv
  refine ⟨IntermediateField.adjoin k (Set.range v), ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral
  · exact ⟨fun i => ⟨v i, IntermediateField.subset_adjoin k _ (Set.mem_range_self i)⟩, hv⟩

end Q473.CE74.Witness991
#print axioms Q473.CE74.Witness991.jointTransfer