import Q473Plus.Cad.EtaleFiber
namespace Q473Plus.Effect.RankTables
open Module
variable {L Ω B H : Type} [Field L] [Field Ω] [Algebra L Ω] [IsGalois L Ω]
    [CommRing B] [Algebra L B] [FiniteDimensional L B] [Finite H]

theorem split_on_points (x : H → B →ₐ[L] L) (inj : Function.Injective x)
    (size : finrank L B = Nat.card H) :
    ∃ e : B ≃ₐ[L] (H → L), ∀ b i, e b i = x i b := by
  classical
  let := Fintype.ofFinite H
  let ev : B →ₐ[L] (H → L) := AlgHom.pi x
  have sep (i j : H) : ∃ b : B, x i b = 1 ∧ (i ≠ j → x j b = 0) := by
    by_cases h : i = j
    · exact ⟨1,map_one _,fun hn => (hn h).elim⟩
    obtain ⟨b,hb⟩ : ∃ b, x i b ≠ x j b := by
      by_contra! he
      exact h (inj (AlgHom.ext he))
    refine ⟨(x i b - x j b)⁻¹ • (b - algebraMap L B (x j b)),?_,?_⟩
    · simp [Algebra.smul_def,inv_mul_cancel₀ (sub_ne_zero.mpr hb)]
    · intro _
      simp
  choose d hd hz using sep
  have onto : Function.Surjective ev := by
    intro y
    refine ⟨∑ i, y i • ∏ j, d i j,?_⟩
    funext k
    change x k _ = y k
    rw [map_sum,Finset.sum_eq_single k]
    · simp [map_smul,map_prod,hd]
    · intro i _ hi
      rw [map_smul,map_prod,Finset.prod_eq_zero (Finset.mem_univ k) (hz i k hi),smul_zero]
    · simp
  have he : finrank L B = finrank L (H → L) := by simp [size,Nat.card_eq_fintype_card]
  have bij : Function.Bijective ev.toLinearMap :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr onto,onto⟩
  exact ⟨AlgEquiv.ofBijective ev bij,fun _ _ => rfl⟩

theorem etale_split_fixed (x : H → B →ₐ[L] Ω) (inj : Function.Injective x)
    (size : finrank L B = Nat.card H)
    (fixed : ∀ i (σ : Ω ≃ₐ[L] Ω) b, σ (x i b) = x i b) :
    ∃ e : B ≃ₐ[L] (H → L), ∀ b i, algebraMap L Ω (e b i) = x i b := by
  choose z hz using fun i => Cad.descend_fiber (x i) (fixed i)
  have hi : Function.Injective z := by
    intro i j h
    apply inj
    exact AlgHom.ext fun b => by rw [← hz i,← hz j,h]
  obtain ⟨e,he⟩ := split_on_points z hi size
  exact ⟨e,fun b i => by rw [he,hz]⟩
end Q473Plus.Effect.RankTables
