import Mathlib

/-!
# Density under dominant rational maps and base change

The value of a rational map outside its open domain is arbitrary.
For base change one needs information on the fibers above the specified
points. An open projection alone gives density of the full inverse image.
-/

namespace Q473.Height

variable {X Y P : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A dominant map on an open domain carries a dense set of points in the
ambient space to a dense set after restriction to that domain. -/
theorem dense_of_dominant_on_open {f : X → Y} {U S : Set X} {T : Set Y}
    (hU : IsOpen U) (hf : ContinuousOn f U) (dominant : Dense (f '' U))
    (maps : Set.MapsTo f (S ∩ U) T) (hS : Dense S) : Dense T := by
  refine dense_iff_inter_open.mpr fun V hV hne => ?_
  obtain ⟨_, hy, x, hx, rfl⟩ := dense_iff_inter_open.mp dominant V hV hne
  obtain ⟨W, hW, heq⟩ := continuousOn_iff'.mp hf V hV
  have hopen : IsOpen (f ⁻¹' V ∩ U) := by
    rw [heq]
    exact hW.inter hU
  obtain ⟨z, hz, hzS⟩ :=
    dense_iff_inter_open.mp hS (f ⁻¹' V ∩ U) hopen ⟨x, hy, hx⟩
  exact ⟨f z, hz.1, maps ⟨hzS, hz.2⟩⟩

/-- Non-density on the target descends along a dominant rational map. -/
theorem not_dense_of_dominant_on_open {f : X → Y} {U S : Set X} {T : Set Y}
    (hU : IsOpen U) (hf : ContinuousOn f U) (dominant : Dense (f '' U))
    (maps : Set.MapsTo f (S ∩ U) T) (hT : ¬ Dense T) : ¬ Dense S :=
  fun hS => hT (dense_of_dominant_on_open hU hf dominant maps hS)

/-- For an open projection, any set containing the entire inverse image
of a dense set is dense. -/
theorem dense_of_open_base_change {π : Y → X} {S : Set X} {T : Set Y}
    (hπ : IsOpenMap π) (hS : Dense S) (hcover : π ⁻¹' S ⊆ T) : Dense T := by
  refine dense_iff_inter_open.mpr fun V hV hne => ?_
  obtain ⟨_, ⟨y, hy, rfl⟩, hyS⟩ :=
    dense_iff_inter_open.mp hS (π '' V) (hπ V hV) (hne.image π)
  exact ⟨y, hy, hcover hyS⟩

/-- Over a rational point, field extension has a one-point topological
fiber. In that situation one lift in the prescribed set suffices. -/
theorem dense_of_singleton_fibers {π : Y → X} {S : Set X} {T : Set Y}
    (hπ : IsOpenMap π) (hS : Dense S)
    (hlift : ∀ x ∈ S, ∃ y ∈ T, π y = x)
    (hUnique : ∀ x ∈ S, (π ⁻¹' {x}).Subsingleton) : Dense T := by
  apply dense_of_open_base_change hπ hS
  intro y hy
  obtain ⟨z, hz, heq⟩ := hlift (π y) hy
  have hequal : y = z := hUnique (π y) hy (Set.mem_singleton _) heq
  exact hequal.symm ▸ hz

/-- Parametrized version for use with the rational points of a variety.
The uniqueness hypothesis is imposed only over the original points. -/
theorem denseRange_of_open_base_change {π : Y → X} {point : P → X} {lift : P → Y}
    (hπ : IsOpenMap π) (dense : DenseRange point)
    (commutes : ∀ p, π (lift p) = point p)
    (hUnique : ∀ p, (π ⁻¹' {point p}).Subsingleton) : DenseRange lift := by
  refine dense_of_singleton_fibers (S := Set.range point) (T := Set.range lift)
    hπ dense ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨lift p, ⟨p, rfl⟩, commutes p⟩
  · rintro _ ⟨p, rfl⟩
    exact hUnique p

end Q473.Height
