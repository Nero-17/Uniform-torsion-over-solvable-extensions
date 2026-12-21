import CadGenericRestriction
import Q473Plus.Cad.DenseSpectrum

namespace Q473Plus.Cad
variable {C X Y Ω H G ι : Type} [TopologicalSpace C] [TopologicalSpace Y]
  [Field Ω] [Group H] [TopologicalSpace H] [Group G]

theorem GenericCoordinates.bad_chart_detection
    {pt : X → Y} {i : ι} {f : G →* Frames ι H}
    (data : GenericCoordinates (Ω := Ω) pt i f)
    (cfg : X → C) (Z U : Set C) (hu : IsOpen U) (hne : (Z ∩ U).Nonempty)
    (bad : Set X)
    (hd : ∀ V : Set C, IsOpen V → (Z ∩ V).Nonempty →
      Dense (pt '' {x | x ∈ bad ∧ cfg x ∈ Z ∩ V})) :
    GenericCoordinates (Ω := Ω) (fun y : ↥(cfg ⁻¹' (Z ∩ U)) => pt y.val) i f ∧
    ∃ (R A : Type) (_ : CommRing R) (_ : IsDomain R) (_ : CharZero R)
      (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.FiniteType R A)
      (v : Y → R →+* Ω) (g : X → A →+* Ω),
      DenseRange (fun x : ↥{x | x ∈ bad ∧ cfg x ∈ Z ∩ U} =>
        evaluationSpectrum v (pt x.val)) ∧
      ∀ r : R, r ≠ 0 → ∃ x ∈ bad, cfg x ∈ Z ∩ U ∧ g x (algebraMap R A r) ≠ 0 := by
  refine ⟨data.restrict_configuration cfg Z U, ?_⟩
  obtain ⟨R,A,rr,dom,char,ra,alg,ft,v,g,ρ,surj,hc,hr,compat,point⟩ := data
  let D : Set X := {x | x ∈ bad ∧ cfg x ∈ Z ∩ U}
  have dense : Dense (pt '' D) := hd U hu hne
  have full : DenseRange (fun x : ↥D => evaluationSpectrum v (pt x.val)) := by
    intro z
    let T := closure (Set.range (fun x : ↥D => evaluationSpectrum v (pt x.val)))
    have sub : pt '' D ⊆ evaluationSpectrum v ⁻¹' T := by
      rintro y ⟨x,hx,rfl⟩
      change evaluationSpectrum v (pt x) ∈ T
      exact subset_closure ⟨⟨x,hx⟩,rfl⟩
    have all : Set.range (evaluationSpectrum v) ⊆ T := by
      rintro y ⟨a,rfl⟩
      exact closure_minimal sub (isClosed_closure.preimage hc) (dense a)
    exact closure_minimal all isClosed_closure (hr z)
  refine ⟨R,A,rr,dom,char,ra,alg,ft,v,g,full,?_⟩
  intro r nr
  by_contra no
  apply nr
  apply evaluation_reduced v hr r
  intro y
  have sub : pt '' D ⊆ {a | v a r = 0} := by
    rintro a ⟨x,hx,rfl⟩
    change v (pt x) r = 0
    rw [← compat x r]
    exact Classical.byContradiction fun h => no ⟨x,hx.1,hx.2,h⟩
  exact closure_minimal sub (evaluation_closed v hc r) (dense y)

end Q473Plus.Cad
