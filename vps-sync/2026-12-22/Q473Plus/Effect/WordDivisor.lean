import Q473Plus.Effect.WordFormula
import Q473Plus.Effect.WordPull
import Q473Plus.Effect.WordHomogeneous
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r b p s : ℕ}

def wordDivisor (one : R) (deg : Fin s → ℕ)
    (slots : (Σ i, Fin (deg i) → Fin r) ≃ Fin b) (i : Fin s) :
    Formula (R ⊕ (Fin b ⊕ Fin p)) (Fin r) :=
  wordFormula one (fun w : Fin (deg i) → Fin r => slots ⟨i,w⟩)

def freeDivisorChart (one : R) : Query R (Fin b ⊕ Fin p) :=
  .atom (.zero (.sub (.coeff one) (.coeff one)))

theorem word_divisor_lift (c : R → k) (one : R) (hc : c one = 1)
    (deg : Fin s → ℕ) (slots : (Σ i, Fin (deg i) → Fin r) ≃ Fin b)
    (x y : Fin p → Ω) (f : (Fin r → Ω) ≃ₗ[Ω] (Fin r → Ω)) :
    let g := wordDivisor (p := p) one deg slots
    let chart := freeDivisorChart (p := p) (b := b) one
    ∀ u : Fin b → Ω, holds c chart (Sum.elim u x) →
      (∀ i, ∃ n, ((g i).poly (familyCoeff c (Sum.elim u x))).IsHomogeneous n) ∧
      ∃ v : Fin b → Ω, holds c chart (Sum.elim v y) ∧
        Ideal.map (symPull f).toRingHom (equations (familyCoeff c (Sum.elim u x)) g) =
          equations (familyCoeff c (Sum.elim v y)) g := by
  intro g chart u _
  let coeff := fun (i : Fin s) (w : Fin (deg i) → Fin r) => u (slots ⟨i,w⟩)
  let v := fun j => wordPull f (coeff (slots.symm j).1) (slots.symm j).2
  refine ⟨?_,v,?_,?_⟩
  · intro i
    refine ⟨deg i,?_⟩
    simp only [g,wordDivisor,wordFormula_poly c one hc]
    exact word_homogeneous (coeff i)
  · simp [chart,freeDivisorChart,holds,Test.holds,Formula.poly]
  · rw [equations, equations, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    change symPull f ((g i).poly (familyCoeff c (Sum.elim u x))) =
      (g i).poly (familyCoeff c (Sum.elim v y))
    have hv (w : Fin (deg i) → Fin r) : v (slots ⟨i,w⟩) = wordPull f (coeff i) w :=
      congrArg (fun q : Σ i, Fin (deg i) → Fin r => wordPull f (coeff q.1) q.2)
        (slots.symm_apply_apply ⟨i,w⟩)
    simp only [g,wordDivisor,wordFormula_poly c one hc,hv]
    exact symPull_word f (coeff i)
end Q473Plus.Effect.Atlas.Query


