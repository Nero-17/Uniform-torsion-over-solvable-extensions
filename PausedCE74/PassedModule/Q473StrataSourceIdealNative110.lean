import SearchExtend19
namespace Q473Plus.Effect.FiniteProof.Extend19
open MvPolynomial
theorem sourceIdealNative110
    {K ι : Type} [Field K]
    (p q : List (MvPolynomial ι K))
    (f : MvPolynomial ι K)
    (hf : f ∈ Ideal.span {g | g ∈ p})
    (x : ι → K) :
    satisfies (f :: p) q x ↔ satisfies p q x := by
  constructor
  · rintro ⟨hp, hq⟩
    exact ⟨fun g hg => hp g (List.mem_cons_of_mem _ hg), hq⟩
  · rintro ⟨hp, hq⟩
    have hle : Ideal.span {g | g ∈ p} ≤ RingHom.ker (MvPolynomial.eval x) := by
      apply Ideal.span_le.mpr
      intro g hg
      exact RingHom.mem_ker.mpr (hp g hg)
    have hfx : MvPolynomial.eval x f = 0 := RingHom.mem_ker.mp (hle hf)
    refine ⟨?_, hq⟩
    intro g hg
    rcases List.mem_cons.mp hg with h | h
    · subst g
      exact hfx
    · exact hp g h
end Q473Plus.Effect.FiniteProof.Extend19
