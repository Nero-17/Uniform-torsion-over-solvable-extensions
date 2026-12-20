import Q473Plus.Effect.AtlasEnumeration

namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial

def numericMultiCode (n k : ℕ) : Formula ℕ (Fin n) :=
  (Encodable.decode (α := Formula ℕ (Fin n)) k).getD (.coeff 0)

variable {K : Type} [Field K]

noncomputable def numericMulti (c : ℕ → K) (n k : ℕ) : MvPolynomial (Fin n) K :=
  (numericMultiCode n k).poly c

theorem numericMulti_onto (c : ℕ → K) (hc : Function.Surjective c) (n : ℕ) :
    Function.Surjective (numericMulti c n) := by
  intro p
  have formula : ∃ f : Formula ℕ (Fin n), f.poly c = p := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      obtain ⟨k,rfl⟩ := hc a
      exact ⟨.coeff k,rfl⟩
    | add p q hp hq =>
      obtain ⟨f,rfl⟩ := hp
      obtain ⟨g,rfl⟩ := hq
      exact ⟨.add f g,rfl⟩
    | mul_X p i hp =>
      obtain ⟨f,rfl⟩ := hp
      exact ⟨.mul f (.var i),rfl⟩
  obtain ⟨f,hf⟩ := formula
  exact ⟨Encodable.encode f, by
    simpa only [numericMulti, numericMultiCode, Encodable.encodek, Option.getD_some] using hf⟩

end Q473Plus.Effect.Payload
