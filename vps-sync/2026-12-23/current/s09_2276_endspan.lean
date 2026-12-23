import Mathlib

namespace Q473.CE74.EndSpan2276

variable {O E ι : Type*} [CommRing O] [AddCommGroup E] [Module O E]
  [Fintype ι] [DecidableEq ι]

theorem sandwich {R M : Subalgebra O (Module.End O E)} (h : R ≤ M)
    (b : Module.Basis ι O R) (c : Module.Basis ι O M) (T : Submodule O E)
    (stable : ∀ r ∈ R, ∀ t ∈ T, r t ∈ T) :
    let f : R →ₗ[O] M := (Subalgebra.inclusion h).toLinearMap
    let P := LinearMap.toMatrix b c f
    let V := Submodule.span O {x : E | ∃ m ∈ M, ∃ t ∈ T, m t = x}
    (∀ m ∈ M, P.det • m ∈ R) ∧ T ≤ V ∧ ∀ v ∈ V, P.det • v ∈ T := by
  intro f P V
  have clearDen : ∀ m ∈ M, P.det • m ∈ R := by
    intro m hm
    let y : M := ⟨m, hm⟩
    let x := b.equivFun.symm (P.adjugate.mulVec (c.equivFun y))
    have eq : f x = P.det • y := by
      apply c.equivFun.injective
      rw [map_smul]
      have coord : P.mulVec (b.equivFun x) = c.equivFun (f x) :=
        LinearMap.toMatrix_mulVec_repr b c f x
      rw [← coord]
      dsimp only [x]
      rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have hv : (x : Module.End O E) = P.det • m := congrArg Subtype.val eq
    rw [← hv]
    exact x.property
  refine ⟨clearDen, ?_, ?_⟩
  · intro t ht
    exact Submodule.subset_span ⟨1, M.one_mem, t, ht, rfl⟩
  · intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, hm, t, ht, rfl⟩ := hx
      exact stable _ (clearDen m hm) t ht
    | zero => rw [smul_zero]; exact T.zero_mem
    | add x y _ _ hx hy => rw [smul_add]; exact T.add_mem hx hy
    | smul a x _ hx => rw [smul_comm P.det a]; exact T.smul_mem a hx

end Q473.CE74.EndSpan2276
