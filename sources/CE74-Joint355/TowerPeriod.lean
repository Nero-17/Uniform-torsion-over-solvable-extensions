import Q473Plus.PeriodDescent
import Q473Plus.Cad.VolumeBridge

open MeasureTheory Filter Set Topology Q473Plus.Volume

namespace Q473Plus.Cad

variable {U V G : Type} [Group U] [Group V] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]

theorem period_sheet_descent (π : U →* V) (sur : Function.Surjective π)
    (γ : U →* G) (dense : DenseRange γ)
    (T : ℕ → Subgroup G) [∀ j, Fintype (G ⧸ T j)]
    (op : ∀ j, IsOpen (T j : Set G))
    (triv : ∀ j a, π a = 1 → ∀ x : G ⧸ T j, γ a • x = x) :
    ∃ σ : ∀ j, V →* Equiv.Perm (G ⧸ T j),
      (∀ j a x, σ j (π a) x = γ a • x) ∧
      (∀ j x y, ∃ v, σ j v x = y) ∧
      ∀ j a n, fixedSheets (σ j (π a)) n =
        fixedSheets (MulAction.toPermHom G (G ⧸ T j) (γ a)) n := by
  choose σ ev transitive using fun j => descend_cover π sur γ dense (T j) (op j) (triv j)
  refine ⟨σ, ev, transitive, ?_⟩
  intro j a n
  have h : σ j (π a) = MulAction.toPermHom G (G ⧸ T j) (γ a) := by
    ext x
    exact ev j a x
  rw [h]

variable [MeasurableSpace G] [BorelSpace G]

theorem period_sheet_limit (π : U →* V) (sur : Function.Surjective π)
    (γ : U →* G) (μ : Measure G) [IsProbabilityMeasure μ]
    (hi : ∀ a : G, ∀ S : Set G, μ ((fun x => a * x) ⁻¹' S) = μ S)
    (T : ℕ → Subgroup G) [∀ j, Fintype (G ⧸ T j)]
    (hc : ∀ j, IsClosed (T j : Set G)) (hm : Antitone T)
    (σ : ∀ j, V →* Equiv.Perm (G ⧸ T j))
    (same : ∀ j a n, fixedSheets (σ j (π a)) n =
        fixedSheets (MulAction.toPermHom G (G ⧸ T j) (γ a)) n)
    (v : V) :
    ∃ a : U, π a = v ∧ ∀ n : ℕ,
      Tendsto (fun j => ((fixedSheets (σ j v) n).card : ℝ) / Fintype.card (G ⧸ T j))
        atTop (𝓝 (μ (conjugacyEvent ((γ a) ^ n) (⋂ j, (T j : Set G)))).toReal) := by
  obtain ⟨a, rfl⟩ := sur v
  refine ⟨a, rfl, ?_⟩
  intro n
  simp only [same]
  exact volume_sheet_limit μ hi T hc hm (γ a) n

theorem period_pullback_projection {X Y Z W : Type*} [TopologicalSpace W]
    (f : X → Z) (g : Y → Z) (sur : Function.Surjective f)
    (r : Y → W) (dense : DenseRange r) :
    Function.Surjective (fun p : {p : X × Y // f p.1 = g p.2} => p.val.2) ∧
    DenseRange (fun p : {p : X × Y // f p.1 = g p.2} => r p.val.2) := by
  have h (y : Y) : ∃ p : {p : X × Y // f p.1 = g p.2}, p.val.2 = y := by
    obtain ⟨x, hx⟩ := sur (g y)
    exact ⟨⟨(x,y), hx⟩, rfl⟩
  refine ⟨h, fun w => closure_mono ?_ (dense w)⟩
  rintro _ ⟨y, rfl⟩
  obtain ⟨p, hp⟩ := h y
  exact ⟨p, congrArg r hp⟩

end Q473Plus.Cad
