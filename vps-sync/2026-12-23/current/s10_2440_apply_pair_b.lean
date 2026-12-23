import Mathlib

open Filter Set
namespace Q473.CE74.ZeroFace

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (f : ι → E →ₗ[ℝ] ℝ) {C D : Set E}

def locus (C : Set E) := {x ∈ C | ∀ i, f i x = 0}

def signedOn (C : Set E) := ∀ i, (∀ x ∈ C, 0 ≤ f i x) ∨ (∀ x ∈ C, f i x ≤ 0)

theorem inheritSign (h : signedOn f C) (hd : D ⊆ C) : signedOn f D := by
  intro i
  exact (h i).imp (fun e x hx => e x (hd hx)) (fun e x hx => e x (hd hx))

theorem face (h : signedOn f C) (hc : Convex ℝ C) :
    Convex ℝ (locus f C) ∧ IsExtreme ℝ C (locus f C) := by
  constructor
  · intro x hx y hy a b ha hb hab
    exact ⟨hc hx.1 hy.1 ha hb hab, fun i => by simp [map_add, hx.2 i, hy.2 i]⟩
  · refine ⟨fun _ hx => hx.1, ?_⟩
    rintro x hx y hy z hz ⟨a,b,ha,hb,_,rfl⟩
    refine ⟨hx, fun i => ?_⟩
    have e := hz.2 i
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e
    rcases h i with p | p
    · exact le_antisymm (le_of_mul_le_mul_left (by
        rw [mul_zero]; linarith [mul_nonneg hb.le (p y hy)]) ha) (p x hx)
    · exact le_antisymm (p x hx) (le_of_mul_le_mul_left (by
        rw [mul_zero]; linarith [mul_nonpos_of_nonneg_of_nonpos hb.le (p y hy)]) ha)

theorem allDirections (h : signedOn f C) {x : E} (hx : x ∈ intrinsicInterior ℝ C)
    (zero : ∀ i, f i x = 0) (y : E) (hy : y ∈ C) : ∀ i, f i y = 0 := by
  obtain ⟨z, hz, rfl⟩ := mem_intrinsicInterior.mp hx
  let ray : ℝ → affineSpan ℝ C := fun t =>
    ⟨t • ((z : E) - y) + (z : E), AffineSubspace.vadd_mem_of_mem_direction
      ((affineSpan ℝ C).direction.smul_mem t
        (AffineSubspace.vsub_mem_direction z.property (subset_affineSpan ℝ C hy))) z.property⟩
  have cont : Continuous ray := by unfold ray; fun_prop
  have hr : ray 0 = z := Subtype.ext (by simp [ray])
  have near : Tendsto ray (nhds 0) (nhds (ray 0)) := cont.continuousAt
  rw [hr] at near
  have ev : ∀ᶠ t in nhds (0 : ℝ), ray t ∈ (Subtype.val ⁻¹' C : Set (affineSpan ℝ C)) :=
    near.eventually (mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨t, ht, he⟩ := ((eventually_mem_nhdsWithin.and
    (ev.filter_mono (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0)))).exists
  change 0 < t at ht
  change t • ((z : E) - y) + (z : E) ∈ C at he
  intro i
  rcases h i with p | p
  · have hp := p _ he
    simp only [map_add, map_smul, map_sub, zero i, smul_eq_mul] at hp
    nlinarith [p y hy]
  · have hp := p _ he
    simp only [map_add, map_smul, map_sub, zero i, smul_eq_mul] at hp
    nlinarith [p y hy]

end Q473.CE74.ZeroFace
#print axioms Q473.CE74.ZeroFace.face
#print axioms Q473.CE74.ZeroFace.allDirections