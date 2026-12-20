import AtlasCoeffEncode

namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial

theorem jacPolynomialFormula {Ω : Type} [Field Ω] {b : ℕ}
    (p : MvPolynomial (Fin b) Ω) :
    ∃ f : Formula Ω (Fin b), f.poly id = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨.coeff a, by simp [Formula.poly]⟩
  | add p q hp hq =>
    obtain ⟨f, hf⟩ := hp
    obtain ⟨g, hg⟩ := hq
    exact ⟨.add f g, by simp [Formula.poly, hf, hg]⟩
  | mul_X p i hp =>
    obtain ⟨f, hf⟩ := hp
    exact ⟨.mul f (.var i), by simp [Formula.poly, hf]⟩

theorem encodeJacPolynomialFamily (K : Type) [Field K] [Algebra K ℂ]
    {I : Type} [Finite I] {b : ℕ} (p : I → MvPolynomial (Fin b) ℂ) :
    ∃ c : ℕ, ∃ z : Fin c → ℂ, ∃ f : I → Formula K (Fin b ⊕ Fin c),
      ∀ i, (specializeGraphParameter z (f i)).poly id = p i := by
  choose g hg using fun i => jacPolynomialFormula (p i)
  obtain ⟨c, z, f, hf⟩ := encodeComplexFamily K (fun _ : I => b) g
  exact ⟨c, z, f, fun i => by rw [hf i, hg i]⟩

#print axioms jacPolynomialFormula
#print axioms encodeJacPolynomialFamily
end Q473Plus.Effect.Atlas.Query
