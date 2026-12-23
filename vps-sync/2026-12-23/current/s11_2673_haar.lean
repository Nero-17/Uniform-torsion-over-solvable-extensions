import Mathlib

namespace Q473.Haar2673
open MeasureTheory
open scoped Classical

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

theorem fixed_mass (K : Subgroup G) (hK : IsOpen (K : Set G))
    [Fintype (G ⧸ K)] (μ : Measure G) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] (γ : G) :
    (μ {g : G | g⁻¹ * γ * g ∈ K}).toReal =
      ((Finset.univ.filter (fun x : G ⧸ K => γ • x = x)).card : ℝ) /
        Fintype.card (G ⧸ K) := by
  let A : G ⧸ K → Set G := fun x => {g | (g : G ⧸ K) = x}
  have fibre (a : G) : A (a : G ⧸ K) = (fun g => a⁻¹ * g) ⁻¹' (K : Set G) := by
    ext g
    change (g : G ⧸ K) = (a : G ⧸ K) ↔ a⁻¹ * g ∈ K
    rw [eq_comm, QuotientGroup.eq]
  have measurableA (x : G ⧸ K) : MeasurableSet (A x) := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    rw [fibre]
    exact (hK.preimage (continuous_const.mul continuous_id)).measurableSet
  have equalA (x : G ⧸ K) : μ (A x) = μ K := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    rw [fibre]
    exact measure_preimage_mul μ _ _
  have mass (s : Finset (G ⧸ K)) :
      (μ (⋃ x ∈ s, A x)).toReal = (s.card : ℝ) * (μ K).toReal := by
    have dis : Set.PairwiseDisjoint (↑s : Set (G ⧸ K)) A := by
      intro i _ j _ hij
      apply Set.disjoint_left.mpr
      intro g hi hj
      exact hij ((show (g : G ⧸ K) = i from hi).symm.trans hj)
    rw [measure_biUnion_finset dis (fun x _ => measurableA x),
      ENNReal.toReal_sum (fun x _ => measure_ne_top μ (A x))]
    simp [equalA]
  have allA : (⋃ x ∈ (Finset.univ : Finset (G ⧸ K)), A x) = Set.univ := by
    ext g
    simp [A]
  have total := mass Finset.univ
  rw [allA, measure_univ, ENNReal.toReal_one, Finset.card_univ] at total
  let S := Finset.univ.filter (fun x : G ⧸ K => γ • x = x)
  have event : {g : G | g⁻¹ * γ * g ∈ K} = ⋃ x ∈ S, A x := by
    ext g
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, A, S, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hg
      refine ⟨(g : G ⧸ K), ?_, rfl⟩
      change ((γ * g : G) : G ⧸ K) = (g : G ⧸ K)
      rw [eq_comm, QuotientGroup.eq, ← mul_assoc]
      exact hg
    · rintro ⟨x, hx, rfl⟩
      change ((γ * g : G) : G ⧸ K) = (g : G ⧸ K) at hx
      rw [eq_comm, QuotientGroup.eq, ← mul_assoc] at hx
      exact hx
  rw [event, mass, eq_div_iff (by positivity : (Fintype.card (G ⧸ K) : ℝ) ≠ 0)]
  change (S.card : ℝ) * (μ K).toReal * _ = (S.card : ℝ)
  calc
    _ = (S.card : ℝ) * ((Fintype.card (G ⧸ K) : ℝ) * (μ K).toReal) := by ring
    _ = _ := by rw [← total, mul_one]

end Q473.Haar2673
