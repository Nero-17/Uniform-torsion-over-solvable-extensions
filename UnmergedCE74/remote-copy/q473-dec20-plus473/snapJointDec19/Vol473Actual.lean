import Vol473Source

open AlgebraicGeometry Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
open scoped Classical

theorem vol473OrderOfMarkedSections
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    {J ι : Type} (W : J → Z.Opens) [∀ j, Nonempty (W j)] [∀ j, Algebra ℂ Γ(Z, W j)]
    (hZ : ∀ j (c : ℂ), Z.germToFunctionField (W j) (algebraMap ℂ Γ(Z, W j) c) =
      algebraMap ℂ Z.functionField c)
    (w : J → Z.functionFieldˣ) (m : ℕ) (equations : ι → ∀ j, Γ(Z, W j))
    (j : J) {R : Type*} [CommRing R] (φ : Γ(Z, W j) →+* R)
    (z : R) (f : ↥(markedCoefficientSpace Z W hZ w m equations) → R)
    (e l d : ℕ) (ε s : ℝ) (finite marked : Prop)
    (hε : 0 < ε) (he : 1 ≤ (e : ℝ)) (hs : 0 < s)
    {I : Type*} [Fintype I] (x : I → R) (v : I → ℕ) (u : R)
    (ray : ∀ i, z ^ (e * v i) ∣ x i)
    (clear : (l : ℝ) = m * ε)
    (short : finite → ε * ((∑ i, v i : ℕ) : ℝ) < 1 →
      (d : ℝ) * s = m ∧ z ^ e ∣ u)
    (branch : marked → ∃ i, z ^ e ∣ φ (equations i j))
    (rule : ε * ((∑ i, v i : ℕ) : ℝ) < 1 →
      (if finite then (e : ℝ) < s else ε * e * ((∑ i, v i : ℕ) : ℝ) < 1) → marked)
    (chart : ∀ (t : ↥(markedCoefficientSpace Z W hZ w m equations)) r, genericSection Z W w j (hZ j) r = t.val →
      (∏ i, x i) ^ l * u ^ d * φ r ∣ f t) :
    vol473LocalOrder z f m := by
  have lift : ∀ t : ↥(markedCoefficientSpace Z W hZ w m equations),
      ∃ r, genericSection Z W w j (hZ j) r = t.val := by
    intro t
    exact ((marked_space_le Z W hZ w m equations).trans (iInf_le _ j)) t.property
  choose y hy using lift
  by_cases hm : marked
  · obtain ⟨i, hi⟩ := branch hm
    refine vol473OrderOfMonomials φ z f m e l d ε s finite marked hε he hs
      x v u (Ideal.span {equations i j}) y ray clear short ?_ ?_ rule (fun t => chart t _ (hy t))
    · intro _ a ha
      exact dvd_trans hi (map_dvd φ (Ideal.mem_span_singleton.mp ha))
    · intro _ t
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact marked_coefficient_dvd Z W hZ w m equations t j _ (hy t) i
  · exact vol473OrderOfMonomials φ z f m e l d ε s finite marked hε he hs
      x v u ⊥ y ray clear short (fun h => (hm h).elim) (fun h => (hm h).elim)
      rule (fun t => chart t _ (hy t))

end Q473Plus.Cad

