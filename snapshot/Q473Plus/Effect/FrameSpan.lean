import Q473Plus.Effect.StalkSpan
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} (M : X.Modules)
theorem frame_spans {U : X.Opens} (u : Γ(M,U))
    (localFrame : ∀ (V : X.Opens) (i : V ≤ U) (s : Γ(M,V)),
      ∃ a : Γ(X,V), a • M.presheaf.map (homOfLE i).op u = s)
    (x : X) (hx : x ∈ U) : spansAt M u x hx := by
  apply top_unique
  intro y _
  obtain ⟨V,hy,s,rfl⟩ := M.presheaf.exists_germ_eq y
  have h : x ∈ V ⊓ U := ⟨hy,hx⟩
  obtain ⟨a,ha⟩ := localFrame (V ⊓ U) inf_le_right
    (M.presheaf.map (homOfLE inf_le_left).op s)
  apply Submodule.mem_span_singleton.mpr
  refine ⟨X.presheaf.germ _ x h a, ?_⟩
  have hu := ConcreteCategory.congr_hom
    (M.presheaf.germ_res (homOfLE (inf_le_right : V ⊓ U ≤ U)) x h) u
  have hs := ConcreteCategory.congr_hom
    (M.presheaf.germ_res (homOfLE (inf_le_left : V ⊓ U ≤ V)) x h) s
  rw [ConcreteCategory.comp_apply] at hu hs
  rw [← hu,← hs,← ha]
  exact ((underlyingModule M).germ_smul x _ h a _).symm
end
end Q473Plus.Effect.Payload
