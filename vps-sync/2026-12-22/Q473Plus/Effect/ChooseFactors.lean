import Q473Plus.Effect.ActualPresentation
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {J S : Type} [Field S]
  (M : X.Modules) (U : J → X.Opens)
  (f : ∀ i, SheafOfModules.over M (U i) ≅ SheafOfModules.unit _)

theorem choose_factors [Nonempty J] (p : X) (hp : ∀ i, p ∈ U i)
    (e : X.presheaf.stalk p ≃+* S) (h : J → Sˣ) :
    ∃ t : J → Sˣ, ∀ i k, e.symm (chartFactor h t (0,1) i) • M.presheaf.germ _ p (hp i)
        (frameOfIso M (U i) (f i)) =
      e.symm (chartFactor h t (0,1) k) • M.presheaf.germ _ p (hp k)
        (frameOfIso M (U k) (f k)) := by
  let u := fun i => frameOfIso M (U i) (f i)
  let j := Classical.arbitrary J
  have nz : M.presheaf.germ (U j) p (hp j) (u j) ≠ 0 := by
    intro he
    obtain ⟨V,hV,iV,iW,eq⟩ := M.presheaf.germ_eq _ (hp j) (hp j) (u j) 0
      (by rw [he,map_zero])
    have z := isoCoord_one M (U j) (f j)
    have hv := isoCoord_res M (U j) (f j) (leOfHom iV) (u j)
    rw [show homOfLE (leOfHom iV) = iV from rfl,eq,map_zero] at hv
    rw [show isoCoord M (U j) (f j) (U j) (u j) = 1 from z,map_one] at hv
    have bad : (0 : Γ(X,V ⊓ U j)) = 1 := by
      unfold isoCoord at hv
      erw [map_zero (M.presheaf.map _).hom,map_zero ((f j).hom.val.app _).hom] at hv
      exact hv
    have q := congrArg (X.presheaf.germ (V ⊓ U j) p ⟨hV,hp j⟩) bad
    simpa using q
  have fact (i : J) : ∃ b : Sˣ, e.symm (b : S) • M.presheaf.germ (U i) p (hp i) (u i) =
      M.presheaf.germ (U j) p (hp j) (u j) := by
    have gen := frame_spans M (u i) (iso_local_frame M _ (f i)) p (hp i)
    unfold spansAt at gen
    have mem := (show M.presheaf.germ (U j) p (hp j) (u j) ∈
      Submodule.span (X.presheaf.stalk p) ({M.presheaf.germ (U i) p (hp i) (u i)} :
        Set (stalkSpace M p)) by rw [gen]; trivial)
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp mem
    have nr : r ≠ 0 := fun he => nz (hr.symm.trans (by rw [he,zero_smul]))
    refine ⟨Units.mk0 (e r) (by simpa using e.injective.ne nr), ?_⟩
    simpa using hr
  choose t ht using fact
  refine ⟨t, fun i k => ?_⟩
  simpa [chartFactor,u] using (ht i).trans (ht k).symm
end
end Q473Plus.Effect.Payload
