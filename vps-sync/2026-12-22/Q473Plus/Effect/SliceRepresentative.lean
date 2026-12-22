import Q473Plus.Effect.Rotate
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {Ω I : Type} [Field Ω]

theorem slice_representative (J : Ideal (MvPolynomial I Ω)) (j : I)
    (hj : Ideal.Quotient.mk J (X j) = 1) (f : MvPolynomial I Ω) :
    ∃ (d : ℕ) (g : MvPolynomial I Ω), g.IsHomogeneous d ∧
      Ideal.Quotient.mk J g = Ideal.Quotient.mk J f := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0,C a,isHomogeneous_C _ _,rfl⟩
  | add p q hp hq =>
    obtain ⟨d,g,hg,eg⟩ := hp
    obtain ⟨e,h,hh,eh⟩ := hq
    have hs : (g * X j ^ e).IsHomogeneous (d+e) := by
      simpa using hg.mul ((isHomogeneous_X Ω j).pow e)
    have ht : (h * X j ^ d).IsHomogeneous (d+e) := by
      simpa [Nat.add_comm] using hh.mul ((isHomogeneous_X Ω j).pow d)
    refine ⟨_,_,hs.add ht,?_⟩
    simp only [map_add,map_mul,map_pow,eg,eh,hj,one_pow,mul_one]
  | mul_X p i hp =>
    obtain ⟨d,g,hg,eg⟩ := hp
    refine ⟨_,_,hg.mul (isHomogeneous_X Ω i),?_⟩
    rw [map_mul,map_mul,eg]
end Q473Plus.Effect.Atlas.Query
