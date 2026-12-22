import Q473Plus.Effect.ChartPull
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X Y : Scheme.{0}} (M : X.Modules) (U : X.Opens)
  (f : SheafOfModules.over M U ≅ SheafOfModules.unit _)
  {F : Type} [Field F] (x : Spec (CommRingCat.of F) ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ U)

theorem frame_nonzero : fibreValue M x (frameOfIso M U f) h ≠ 0 := by
  intro hz
  let p := chartPull M U f x h
  have a : p.app (x ⁻¹ᵁ U) (pullSection M x (frameOfIso M U f)) =
      (1 : Γ(Spec (CommRingCat.of F),x ⁻¹ᵁ U)) :=
    (chartPull_app M U f x h U _).trans (evalChart_frame M U f x h)
  have q := ConcreteCategory.congr_hom (p.mapPresheaf.naturality (homOfLE h).op)
    (pullSection M x (frameOfIso M U f))
  change p.app ⊤ (fibreValue M x (frameOfIso M U f) h) =
    (Spec (CommRingCat.of F)).presheaf.map (homOfLE h).op
      (p.app (x ⁻¹ᵁ U) (pullSection M x (frameOfIso M U f))) at q
  rw [hz,a] at q
  have z : (0 : Γ(Spec (CommRingCat.of F),⊤)) = 1 := by
    rw [← map_one ((Spec (CommRingCat.of F)).presheaf.map (homOfLE h).op).hom]
    exact (map_zero (p.app ⊤).hom).symm.trans q
  have nz := congrArg (Scheme.ΓSpecIso (.of F)).hom z
  exact zero_ne_one (by simpa using nz : (0 : F) = 1)
end
end Q473Plus.Effect.Payload
