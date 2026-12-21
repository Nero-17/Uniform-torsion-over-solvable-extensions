import Tate98L7

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Regular80F7
open scoped Classical

variable {K L Γ G : Type} [Field K] [Field L] [Algebra K L]
  [Group Γ] [MulSemiringAction Γ L] [FaithfulSMul Γ L] [Group G]

theorem isolate98M7 (S : Submodule L (G → L)) (s : Finset Γ) (hs : 1 ∈ s)
    (f : Γ → G → L) (h : ∀ a : L, (∑ σ ∈ s, (σ • a) • f σ) ∈ S) :
    f 1 ∈ S := by
  revert hs f
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs f h
    by_cases he : ∀ σ ∈ s, σ = 1
    · have eq : s = {1} := by
        ext σ
        rw [Finset.mem_singleton]
        exact ⟨he σ, fun hσ => hσ.symm ▸ hs⟩
      simpa [eq] using h 1
    push Not at he
    obtain ⟨τ, ht, hn⟩ := he
    have ex : ∃ c : L, c ≠ τ • c := by
      by_contra! hc
      apply hn
      exact eq_of_smul_eq_smul (fun c : L => (hc c).symm.trans (one_smul Γ c).symm)
    obtain ⟨c, hc⟩ := ex
    let w : Γ → G → L := fun σ => (σ • c - τ • c) • f σ
    have hw : ∀ a : L, (∑ σ ∈ s.erase τ, (σ • a) • w σ) ∈ S := by
      intro a
      have hz : (τ • a) • w τ = 0 := by simp [w]
      rw [← add_zero (∑ σ ∈ s.erase τ, (σ • a) • w σ), ← hz,
        Finset.sum_erase_add _ _ ht]
      have hm := S.sub_mem (h (a * c)) (S.smul_mem (τ • c) (h a))
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib] at hm
      convert hm using 1
      apply Finset.sum_congr rfl
      intro σ _
      dsimp [w]
      rw [smul_smul, mul_sub, sub_smul, smul_mul', smul_smul, mul_comm (τ • c) (σ • a)]
    have hw1 := ih (s.erase τ) (Finset.erase_ssubset ht)
      (Finset.mem_erase.mpr ⟨Ne.symm hn, hs⟩) w hw
    change ((1 : Γ) • c - τ • c) • f 1 ∈ S at hw1
    rw [one_smul] at hw1
    simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hc)] using
      S.smul_mem (c - τ • c)⁻¹ hw1

variable [Fintype Γ] [SMulCommClass Γ K L]

theorem spanTwist98M7 (ρ : Γ →* G) (U : Submodule K (G → L))
    (mem : ∀ v : G → L, (∀ σ : Γ, ∀ i : G, v (i * (ρ σ)⁻¹) = σ • v i) → v ∈ U) :
    Submodule.span L (U : Set (G → L)) = ⊤ := by
  apply top_unique
  intro v _
  let f : Γ → G → L := fun σ i => σ • v (i * ρ σ)
  have h : ∀ a : L, (∑ σ : Γ, (σ • a) • f σ) ∈ Submodule.span L (U : Set (G → L)) := by
    intro a
    apply Submodule.subset_span
    apply mem
    intro τ i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
    rw [← Equiv.sum_comp (Equiv.mulLeft τ)
      (fun σ : Γ => (σ • a) * f σ (i * (ρ τ)⁻¹))]
    apply Finset.sum_congr rfl
    intro σ _
    change ((τ * σ) • a) * ((τ * σ) • v (i * (ρ τ)⁻¹ * ρ (τ * σ))) =
      τ • ((σ • a) * (σ • v (i * ρ σ)))
    rw [map_mul, mul_assoc i, inv_mul_cancel_left, mul_smul, mul_smul, smul_mul']
  simpa [f] using isolate98M7 (Submodule.span L (U : Set (G → L)))
    Finset.univ (Finset.mem_univ 1) f h

variable [Infinite K] (A : AbelianVariety K) {r : ℕ}
variable [MulAction Γ ((Fin r → ZMod 3) ≃+ (division A.Points 3))] (m : ((Fin r → ZMod 3) ≃+ (division A.Points 3)))

theorem frameSpan98M7
    (commute : ∀ (σ : Γ) (n : ((Fin r → ZMod 3) ≃+ (division A.Points 3))) (g : AddAut (Fin r → ZMod 3)),
      σ • change84G5 A n g = change84G5 A (σ • n) g) :
    Submodule.span L (twist98L7 A m Γ L : Set (AddAut (Fin r → ZMod 3) → L)) = ⊤ := by
  choose c hc using fun σ : Γ => (uniqueChange84G5 A m (σ • m)).exists
  have inj := (orbit84G5 A m).1
  let ρ : Γ →* AddAut (Fin r → ZMod 3) := {
    toFun := c
    map_one' := by
      apply inj
      rw [hc, one_smul]
      exact AddEquiv.ext (fun _ => rfl)
    map_mul' := by
      intro σ τ
      apply inj
      rw [hc, mul_smul, ← hc τ, commute, ← hc σ]
      exact AddEquiv.ext (fun _ => rfl) }
  apply spanTwist98M7 ρ
  intro v hv σ g hg i
  have he : g = c σ := inj (hg.trans (hc σ).symm)
  rw [he]
  exact hv σ i

theorem framePoint98M7 [Finite (AddAut (Fin r → ZMod 3))]
    (commute : ∀ (σ : Γ) (n : ((Fin r → ZMod 3) ≃+ (division A.Points 3))) (g : AddAut (Fin r → ZMod 3)),
      σ • change84G5 A n g = change84G5 A (σ • n) g) :
    ∃ v ∈ twist98L7 A m Γ L, evalPoint84 L (AddAut (Fin r → ZMod 3)) v ∈ freeOpen84 L (AddAut (Fin r → ZMod 3)) :=
  twistFree90H7 (twist98L7 A m Γ L) (frameSpan98M7 A m commute)

end Q473Plus.Effect.RankTables



