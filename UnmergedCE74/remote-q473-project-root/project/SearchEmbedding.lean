import SearchAbsolute

namespace Q473Plus.Effect.FiniteProof
open Polynomial

theorem absoluteEmbedding_iff (i : ℕ) {L : Type} [CommRing L] [Algebra ℚ L] (y : L) :
    aeval y (absoluteRational i) = 0 ↔
      ∃! f : AdjoinRoot (absoluteRational i) →ₐ[ℚ] L,
        f (AdjoinRoot.root (absoluteRational i)) = y := by
  constructor
  · intro h
    have hz : (absoluteRational i).eval₂ (algebraMap ℚ L) y = 0 := h
    let f : AdjoinRoot (absoluteRational i) →ₐ[ℚ] L :=
      { AdjoinRoot.lift (algebraMap ℚ L) y hz with
        commutes' := fun x => DFunLike.congr_fun (AdjoinRoot.lift_comp_of hz) x }
    have hf : f (AdjoinRoot.root (absoluteRational i)) = y := by
      change AdjoinRoot.lift _ _ hz _ = _
      rw [AdjoinRoot.lift_root]
    refine ⟨f,hf,?_⟩
    intro g hg
    ext
    exact hg.trans hf.symm
  · rintro ⟨f,hf,_⟩
    rw [← hf, aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]

theorem absoluteEmbedding_injective (i j : ℕ) (hi : absoluteAccept i = true)
    (hj : absoluteAccept j = true) (y : AdjoinRoot (absoluteRational j))
    (h : aeval y (absoluteRational i) = 0) :
    ∃ f : AdjoinRoot (absoluteRational i) →ₐ[ℚ] AdjoinRoot (absoluteRational j),
      f (AdjoinRoot.root (absoluteRational i)) = y ∧ Function.Injective f := by
  letI : Fact (Irreducible (absoluteRational i)) := ⟨((absoluteAccept_spec i).mp hi).2⟩
  letI : Fact (Irreducible (absoluteRational j)) := ⟨((absoluteAccept_spec j).mp hj).2⟩
  obtain ⟨f,hf,_⟩ := (absoluteEmbedding_iff i y).mp h
  exact ⟨f,hf,f.injective⟩

#print axioms absoluteEmbedding_iff
#print axioms absoluteEmbedding_injective
end Q473Plus.Effect.FiniteProof
