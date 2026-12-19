import Q473Plus.Effect.VolumeBridge
namespace Q473Plus.Effect.RankTables
open Module

/-- Minkowski II, upper inequality for the cube [-1,1]^r of volume 2^r.
The lattice is expressed in orthonormal coordinates on its real span. -/
def CubeMinimaReference : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (b : Fin r → V), LinearIndependent ℝ b →
    ∀ e : (Submodule.span ℝ (Set.range b)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r),
    ∃ μ : Fin r → ℝ, (∀ i, 0 < μ i) ∧
      (∏ i, μ i) ≤ Real.sqrt |(Matrix.gram ℝ b).det| ∧
      ∀ i, ∃ u : Fin (i.val+1) → V, LinearIndependent ℝ u ∧
        ∀ t, (∃ c : Fin r → ℤ, u t = ∑ l, c l • b l) ∧
          ∃ h : u t ∈ Submodule.span ℝ (Set.range b), ∀ l, |e ⟨u t,h⟩ l| ≤ μ i

theorem cube_minima {r : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (ref : CubeMinimaReference)
    (j : (Fin r → ℤ) →+ V) (li : LinearIndependent ℝ (fun i : Fin r => j (Pi.single i 1)))
    (radii : Fin r → ℝ) (pos : ∀ i, 0 < radii i)
    (low : ∀ i, finrank ℝ (Submodule.span ℝ (j '' {x | ‖j x‖ < radii i})) ≤ i.val) :
    (∏ i, radii i) ≤ (Real.sqrt r)^r * Real.sqrt |(Matrix.gram ℝ
      (fun i : Fin r => j (Pi.single i 1))).det| := by
  rcases Nat.eq_zero_or_pos r with h|h
  · subst r
    simp
  let b := fun i : Fin r => j (Pi.single i 1)
  let W := Submodule.span ℝ (Set.range b)
  have dim : finrank ℝ W = r := (finrank_span_eq_card li).trans (Fintype.card_fin r)
  let e := ((stdOrthonormalBasis ℝ W).reindex (finCongr dim)).repr
  obtain ⟨μ,hμ,hm,hit⟩ := ref r h V b li e
  have bound (i : Fin r) : radii i ≤ Real.sqrt r * μ i := by
    by_contra! bad
    obtain ⟨u,hu,hb⟩ := hit i
    have sub : Set.range u ⊆ j '' {x | ‖j x‖ < radii i} := by
      rintro _ ⟨t,rfl⟩
      obtain ⟨⟨c,hc⟩,hv,hbox⟩ := hb t
      have eq : j c = u t := by
        have exp : c = ∑ l, c l • (Pi.single l 1 : Fin r → ℤ) := by
          ext l
          simp [Finset.sum_apply, Pi.single_apply]
        calc
          _ = j (∑ l, c l • (Pi.single l 1 : Fin r → ℤ)) := congrArg j exp
          _ = _ := by simp only [map_sum,map_zsmul,← hc,b]
      refine ⟨c,?_,eq⟩
      change ‖j c‖ < radii i
      rw [eq]
      apply lt_of_le_of_lt _ bad
      change ‖(⟨u t,hv⟩ : W)‖ ≤ _
      rw [← e.norm_map,EuclideanSpace.norm_eq]
      have hsum : (∑ l, ‖e ⟨u t,hv⟩ l‖ ^ 2) ≤ ∑ _l : Fin r, μ i ^ 2 := by
        apply Finset.sum_le_sum
        intro l _
        exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [Real.norm_eq_abs] using hbox l) 2
      apply (Real.sqrt_le_sqrt hsum).trans
      simp [Real.sqrt_mul,Real.sqrt_sq (hμ i).le]
    have hdim := (Submodule.finrank_mono (Submodule.span_mono (R := ℝ) sub)).trans (low i)
    rw [finrank_span_eq_card hu,Fintype.card_fin] at hdim
    omega
  calc
    _ ≤ ∏ i, (Real.sqrt r * μ i) := Finset.prod_le_prod₀ (fun i _ => (pos i).le) (fun i _ => bound i)
    _ = (Real.sqrt r)^r * ∏ i, μ i := by simp [Finset.prod_mul_distrib]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
end Q473Plus.Effect.RankTables
