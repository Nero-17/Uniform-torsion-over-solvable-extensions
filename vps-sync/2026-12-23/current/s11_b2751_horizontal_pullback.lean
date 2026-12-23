import Mathlib

namespace Q473.Horizontal2751

variable {B X E : Type*}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A local analytic section pulls a horizontal generator back to a horizontal
generator. The preceding filtration space is evaluated at the lifted point. -/
theorem horizontal_pullback {V : Set B} {S : Set X}
    (hV : IsOpen V) (hS : IsOpen S) {s : B → X} {f : X → E}
    (hs : AnalyticOn ℂ s V) (maps : Set.MapsTo s V S)
    (hf : AnalyticOn ℂ f S) (H : X → Submodule ℂ E)
    (horizontal : ∀ x ∈ S, ∀ u : X, fderiv ℂ f x u ∈ H x) :
    AnalyticOn ℂ (f ∘ s) V ∧
      ∀ v ∈ V, ∀ w : B, fderiv ℂ (f ∘ s) v w ∈ H (s v) := by
  refine ⟨hf.comp hs maps, ?_⟩
  intro v hv w
  have sv : AnalyticAt ℂ s v := (hV.analyticOn_iff_analyticOnNhd.mp hs) v hv
  have fv : AnalyticAt ℂ f (s v) :=
    (hS.analyticOn_iff_analyticOnNhd.mp hf) (s v) (maps hv)
  rw [fderiv_comp v fv.differentiableAt sv.differentiableAt]
  exact horizontal (s v) (maps hv) (fderiv ℂ s v w)

end Q473.Horizontal2751
