import AtlasSectionRatioJoin19
import Q473Plus.Effect.AlternatingFrames
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
theorem differential_basis19 {R M I : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Fintype I] [DecidableEq I]
    (d : I → M) (u : M →ₗ[R] (I → R))
    (h : ∀ i j, u (d i) j = if i = j then 1 else 0)
    (sp : Submodule.span R (Set.range d) = ⊤) :
    ∃ b : Module.Basis I R M, ∀ i, b i = d i := by
  have li : LinearIndependent R d := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrArg (fun m : M => u m i) hc
    simpa [map_sum, Finset.sum_apply, Pi.smul_apply, h] using hi
  exact ⟨Module.Basis.mk li sp.ge, fun i => Module.Basis.mk_apply _ _ _⟩

theorem frame_det19 {R M : Type} [CommRing R] {n : ℕ}
    [AddCommGroup M] [Module R M] (b v : Module.Basis (Fin n) R M)
    (ω : AlternatingMap R M R (Fin n)) :
    ω v = b.det v * ω b := by
  simpa only [smul_eq_mul] using alternating_frame_change b v ω
#print axioms differential_basis19
#print axioms frame_det19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
