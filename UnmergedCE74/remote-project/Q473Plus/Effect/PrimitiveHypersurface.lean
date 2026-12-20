import Mathlib
namespace Q473Plus.Effect.RelativeConstants
theorem primitive_hypersurface (k ι : Type) [Field k] {S : Type} [CommRing S] [IsDomain S]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Module.IsTorsionFree (MvPolynomial ι k) S] (s : S) (hs : IsIntegral (MvPolynomial ι k) s) :
    ∃ F : MvPolynomial (Option ι) k,
      F = (MvPolynomial.optionEquivLeft k ι).symm (minpoly (MvPolynomial ι k) s) ∧
      Nonempty ((MvPolynomial (Option ι) k ⧸ Ideal.span {F}) ≃ₐ[k]
        Algebra.adjoin (MvPolynomial ι k) {s}) := by
  let e := MvPolynomial.optionEquivLeft k ι
  let p := minpoly (MvPolynomial ι k) s
  have he : Ideal.span {p} = Ideal.map (e : MvPolynomial (Option ι) k →+* _)
      (Ideal.span {e.symm p}) := by
    rw [Ideal.map_span,Set.image_singleton]
    exact congrArg (fun y => Ideal.span {y}) (e.apply_symm_apply p).symm
  let g := Ideal.quotientEquivAlg _ _ e he
  refine ⟨e.symm p,rfl,⟨g.trans ?_⟩⟩
  exact (minpoly.equivAdjoin hs).restrictScalars k
#print axioms primitive_hypersurface
end Q473Plus.Effect.RelativeConstants
