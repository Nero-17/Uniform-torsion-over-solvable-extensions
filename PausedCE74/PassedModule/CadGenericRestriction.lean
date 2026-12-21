import Q473Plus.Cad.FramedSpectrum

namespace Q473Plus.Cad
variable {Ω X Y ι G H : Type} [Field Ω] [TopologicalSpace Y]
  [Group G] [Group H] {pt : X → Y} {i : ι} {f : G →* Frames ι H}

/-- Restricting the configuration chart reuses its incidence algebra and generic lifts. -/
theorem GenericCoordinates.reindex_chart
    (data : GenericCoordinates (Ω := Ω) pt i f) {X' : Type}
    (r : X' → X) (pt' : X' → Y) (point_eq : ∀ x, pt (r x) = pt' x) :
    GenericCoordinates (Ω := Ω) pt' i f := by
  obtain ⟨R,A,rr,dom,char,ra,alg,ft,v,g,ρ,surj,hc,hd,compat,point⟩ := data
  refine ⟨R,A,rr,dom,char,ra,alg,ft,v,fun x => g (r x),ρ,surj,hc,hd,?_,point⟩
  intro x a
  rw [← point_eq x]
  exact compat (r x) a

theorem GenericCoordinates.restrict_configuration
    (data : GenericCoordinates (Ω := Ω) pt i f)
    {C : Type} (cfg : X → C) (Z U : Set C) :
    GenericCoordinates (Ω := Ω)
      (fun y : ↥(cfg ⁻¹' (Z ∩ U)) => pt y.val) i f :=
  GenericCoordinates.reindex_chart data Subtype.val _ (fun _ => rfl)

end Q473Plus.Cad

