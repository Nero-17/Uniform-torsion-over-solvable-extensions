import CadStalk09
import Q473Plus.Cad.FramedSpectrum

namespace Q473Plus.Cad
open TopologicalSpace
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [TopologicalSpace.NoetherianSpace C]
  {F Ω Y H : Type} [Field F] [Field Ω] [Algebra F Ω] [TopologicalSpace Y]
  [Group H] [TopologicalSpace H] {ι : Type}

set_option maxHeartbeats 1800000 in
theorem FramedSpectrum.actual_stalk07 {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {cfg : X → C} {pt : X → Y}
    {E : X → IntermediateField F Ω} {τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* H}
    {e : ∀ x, (E x →ₐ[F] Ω) ≃ ι} {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (ch : FramedSpectrum p I cfg pt E τ e t K)
    (Z : Closeds C) (hz : IsIrreducible (Z : Set C)) :
    ∃ U : Set C, IsOpen U ∧ ((Z : Set C) ∩ U).Nonempty ∧
      ∀ x : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)),
        ∃ σ : (Ω ≃ₐ[F] Ω) →* Frames ι H,
        ∃ he : ∀ s : Ω ≃ₐ[F] Ω,
          e x.val (s.toAlgHom.comp (E x.val).val) = σ s • e x.val (E x.val).val,
          (frameStalk ι H).residueAction09 (E x.val) σ (e x.val) he = τ x.val ∧
          blockImage (MulAction.stabilizer (Frames ι H) (e x.val (E x.val).val))
            ((frameStalk ι H).onBlock (e x.val (E x.val).val)) σ.range = (τ x.val).range := by
  obtain ⟨U,R,ring,dom,kr,ftR,G,compact,Γ,grp,top,sep,π,f,ρ,base,chart,hd,hc,hs,data,rest⟩ := ch Z hz
  refine ⟨U, ?_, ?_, ?_⟩
  · exact rest.1
  · obtain ⟨_,z⟩ := (show Dense (Set.range chart) from rest.2.2.1).nonempty
    obtain ⟨x,rfl⟩ := z
    exact ⟨x.val,x.property⟩
  intro x
  obtain ⟨χ,_,perm,cmp,_⟩ := data x
  refine ⟨f.comp χ, perm, ?_, ?_⟩
  · exact MonoidHom.ext cmp
  · exact (frameStalk ι H).specialization_image (E x.val) (f.comp χ) (τ x.val)
      (e x.val) perm cmp

end Q473Plus.Cad

