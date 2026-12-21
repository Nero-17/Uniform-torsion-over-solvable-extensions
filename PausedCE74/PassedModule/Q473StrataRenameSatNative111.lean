import SearchExtend19
namespace Q473Plus.Effect.FiniteProof.Extend19
open MvPolynomial
theorem renameSatNative111
    {B X C Y K : Type} [Field K]
    (p q : List (MvPolynomial (B ⊕ X) K))
    (base : C ≃ B) (point : Y ≃ X)
    (u : C → K) (x : Y → K) :
    let r := Equiv.sumCongr base.symm point.symm
    satisfies (p.map (fun g => MvPolynomial.rename r g))
      (q.map (fun g => MvPolynomial.rename r g))
      (Sum.elim u x) ↔
    satisfies p q (Sum.elim (u ∘ base.symm) (x ∘ point.symm)) := by
  intro r
  have hev (g : MvPolynomial (B ⊕ X) K) :
      MvPolynomial.eval (Sum.elim u x) (MvPolynomial.rename r g) =
      MvPolynomial.eval (Sum.elim (u ∘ base.symm) (x ∘ point.symm)) g := by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha =>
      rw [map_mul, map_mul, ha, rename_X, eval_X, map_mul, eval_X]
      cases i <;> rfl
  constructor
  · rintro ⟨hp, hq⟩
    constructor
    · intro g hg
      rw [← hev]
      exact hp _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
    · intro g hg
      rw [← hev]
      exact hq _ (List.mem_map.mpr ⟨g, hg, rfl⟩)
  · rintro ⟨hp, hq⟩
    constructor
    · intro g hg
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      rw [hev]
      exact hp f hf
    · intro g hg
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
      rw [hev]
      exact hq f hf
end Q473Plus.Effect.FiniteProof.Extend19
