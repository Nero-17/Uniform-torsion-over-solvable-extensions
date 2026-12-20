import MonoModelGroup

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup

variable {G A S T : Scheme.{0}} {h : A ⟶ S} {b : T ⟶ S}

theorem monoModelGraphLift (p : G ⟶ pullback h h) [IsIso p] (third : G ⟶ A)
    (a : pullback h h ⟶ A) (ha : a ≫ h = pullback.fst h h ≫ h) (eq : p ≫ a = third)
    (z : S ⟶ A) (hz : z ≫ h = 𝟙 S) (x : Point h b) (n : ℕ) :
    ∃! y : Point h b, graphMultipleWitness p third z hz x n y := by
  refine ⟨multiple a ha z hz x n, ?_, fun y hy =>
    graphMultipleWitness_eq p third a ha eq z hz x n y hy⟩
  change graphMultipleWitness p third z hz x n (multiple a ha z hz x n)
  induction n with
  | zero => simp only [graphMultipleWitness, multiple]
  | succ n ih =>
    simp only [graphMultipleWitness]
    refine ⟨multiple a ha z hz x n, ih, ?_⟩
    apply (graphTriple24_iff p third a ha eq _ _ _).mpr
    rw [multiple]

#print axioms monoModelGraphLift
end Q473Plus.Effect.Payload
