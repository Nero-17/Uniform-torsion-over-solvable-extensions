import CadBranchOrbitTransport29
import Q473Plus.Cad.ResidueOrbit

namespace Q473Plus.Cad

theorem branch_residue_transport30
    {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Normal F Ω]
    (L : IntermediateField F Ω) {m : ℕ}
    [MulAction (Ω ≃ₐ[F] Ω) (Fin m)]
    (label : (L →ₐ[F] Ω) ≃ Fin m)
    (base : ∀ g : Ω ≃ₐ[F] Ω, label (g.toAlgHom.comp L.val) = g • label L.val) :
    (∀ g : Ω ≃ₐ[F] Ω, g • label L.val = label L.val ↔ ∀ x : L, g x.val = x.val) ∧
    (∀ (g : Ω ≃ₐ[F] Ω) (f : L →ₐ[F] Ω),
      label (g.toAlgHom.comp f) = g • label f) ∧
    MulAction.orbit (Ω ≃ₐ[F] Ω) (label L.val) = Set.univ := by
  have fix : ∀ g : Ω ≃ₐ[F] Ω, g • label L.val = label L.val ↔ ∀ x : L, g x.val = x.val := by
    intro g
    rw [← base, label.injective.eq_iff, residue_stabilizer]
  have extn : ∀ f : L →ₐ[F] Ω, ∃ g : Ω ≃ₐ[F] Ω, g.toAlgHom.comp L.val = f := by
    intro f
    obtain ⟨g,h⟩ := residue_extension L f
    exact ⟨g, AlgHom.ext h⟩
  obtain ⟨e,he,act⟩ := branch_orbit_transport29 L (label L.val) extn fix
  have same (f : L →ₐ[F] Ω) : (e f).val = label f := by
    obtain ⟨g,rfl⟩ := extn f
    exact (he g).trans (base g).symm
  refine ⟨fix, ?_, ?_⟩
  · intro g f
    rw [← same, act, same]
  · apply Set.eq_univ_of_forall
    intro j
    obtain ⟨f,rfl⟩ := label.surjective j
    rw [← same f]
    exact (e f).property

end Q473Plus.Cad
