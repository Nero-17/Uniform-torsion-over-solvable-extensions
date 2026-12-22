import Q473Plus.Effect.StdNormalRepresentative
import Q473Plus.Effect.StdConeEq
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial RankTables
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {p r n d e : ℕ}

def standardSaturate (one : R) (d e q t : ℕ)
    (slots : (Fin (chartCount r d) × Fin (chartCount r d)) ⊕
      (Fin (chartCount n e) × Fin (chartCount n e)) ≃ Fin p)
    (raw : Query R (Fin p)) : Query R (Fin p) :=
  let X := fun i j => slots (.inl (i,j))
  let Y := fun i j => slots (.inr (i,j))
  let ma := chartStandard one r d
  let mb := chartStandard one n e
  .some p (.both (coneEqual one (chartFormula one ma X))
    (.both (coneEqual one (chartFormula one mb Y))
      (rename Sum.inl (.both (chartNormalQuery one ma X q)
        (.both (chartNormalQuery one mb Y t) raw)))))

set_option maxHeartbeats 4000000 in
theorem standardSaturate_spec (c : R → k) (one : R) (hc : c one = 1) (d e q t : ℕ)
    (slots : (Fin (chartCount r d) × Fin (chartCount r d)) ⊕
      (Fin (chartCount n e) × Fin (chartCount n e)) ≃ Fin p)
    (raw : Query R (Fin p))
    (good : Ideal (MvPolynomial (Fin 1 × Fin r) Ω) →
      Ideal (MvPolynomial (Fin 1 × Fin n) Ω) → Prop)
    (size : ∀ P Q, good P Q → StandardChart.Cut P d q ∧ StandardChart.Cut Q e t) :
    let X := fun i j => slots (.inl (i,j))
    let Y := fun i j => slots (.inr (i,j))
    let ma := chartStandard one r d
    let mb := chartStandard one n e
    let P := coneIdeal (Ω := Ω) c (chartFormula one ma X)
    let Q := coneIdeal (Ω := Ω) c (chartFormula one mb Y)
    ∀ (spec : ∀ x : Fin p → Ω, holds c (chartNormalQuery one ma X q) x →
      holds c (chartNormalQuery one mb Y t) x → (holds c raw x ↔ good (P x) (Q x))),
      ∀ x : Fin p → Ω, holds c (standardSaturate one d e q t slots raw) x ↔ good (P x) (Q x) := by
  intro X Y ma mb P Q spec x
  simp only [standardSaturate,holds,coneEqual_spec,holds_rename]
  constructor
  · rintro ⟨y,hy,hz,ha,hb,h⟩
    change P y = P x at hy
    change Q y = Q x at hz
    rw [← hy,← hz]
    exact (spec y ha hb).mp h
  · intro hg
    obtain ⟨hp,hq⟩ := size _ _ hg
    obtain ⟨y,ha,hb,hy,hz⟩ := standard_representative c one hc slots (P x) (Q x) hp hq
    refine ⟨y,hy,hz,ha,hb,(spec y ha hb).mpr ?_⟩
    change P y = P x at hy
    change Q y = Q x at hz
    rwa [hy,hz]
end Q473Plus.Effect.Atlas.Query

