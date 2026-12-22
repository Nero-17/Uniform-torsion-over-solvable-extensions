import Q473Plus.Effect.ErasedAffineSolver
import Q473Plus.Effect.AtlasOutput
import Q473Plus.Effect.PatchCutCode
namespace Q473Plus.Effect.Payload
open Atlas
open Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] 
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

variable [DecidableEq K] [DecidableEq S] [Encodable K]
    (A : J → Subalgebra K S) (h t : J → Sˣ)
    (H : Fin l → S × (∀ j, A j))
    (mem : ∀ q, H q ∈ tupleSpace A h t (1,0))
    (hn : ∀ j, (H j).1 ≠ 0)
    (B : Fin l → Subalgebra K S)
    (coord : ∀ q, B q = Algebra.adjoin K (Set.range fun j => (H j).1 / (H q).1))
    {I : Fin l → Type} (idx : ∀ q, I q → J)
    (piv : ∀ q j, (H q).1 = (↑(h (idx q j)) : S)⁻¹)
    (cuts : ∀ q, I q → B q) (nz : ∀ q j, (cuts q j : S) ≠ 0)
    (covers : ∀ q, Ideal.span (Set.range (cuts q)) = ⊤)
    (refineChart : ∀ q j, A (idx q j) ≤
      Algebra.adjoin K (insert (cuts q j : S)⁻¹ (B q : Set S)))
    (solve : ∀ b c : ℕ, ∀ T : J → S × (∀ j, A j),
      (∀ j, T j ∈ tupleSpace A h t (b,-1)) → (∀ j, IsUnit ((T j).2 j)) →
      ∀ N : ℤ, Σ q : Fin l, {p : Atlas.Formula K (Fin l) //
        chartExpression (fun i => (H i).1 / (H q).1) p ≠ 0 ∧
        ∀ j, ∀ v₀ : A j →ₐ[K] K,
          let v := tupleEval A j v₀
          v (H q) ≠ 0 → chartExpression (fun i => v (H i) / v (H q)) p ≠ 0 →
          let height := logHeight (fun w : Fin (b+c) → Fin l => ∏ k, v (H (w k))) -
            logHeight (fun p : J × Fin l => v (T p.1) * v (H p.2)^c)
          height / Module.finrank ℚ K ≤ (height / Module.finrank ℚ K)/2 +
            Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N})

include coord piv nz covers refineChart hn mem solve in
def affineStep : ∀ b c : ℕ, ∀ T : J → S × (∀ j, A j),
      (∀ j, T j ∈ tupleSpace A h t (b,-1)) → (∀ j, IsUnit ((T j).2 j)) →
      ∀ N : ℤ, Σ m : ℕ, {C : (Fin m → Fin l) → K //
        (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
        ∀ j, ∀ v₀ : A j →ₐ[K] K,
          let v := tupleEval A j v₀
          v (projectiveCut A H C) ≠ 0 →
          let height := logHeight (fun w : Fin (b+c) → Fin l => ∏ k, v (H (w k))) -
            logHeight (fun p : J × Fin l => v (T p.1) * v (H p.2)^c)
          height / Module.finrank ℚ K ≤ (height / Module.finrank ℚ K)/2 +
            Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N} := by
  intro b c T ht units N
  obtain ⟨r,p,np,valid⟩ := solve b c T ht units N
  have reg (n : ℕ) (y) (hy : y ∈ chartSpace A h t (n,0)) :
          y / (H r).1 ^ n ∈ Algebra.adjoin K (Set.range fun i => (H i).1 / (H r).1) := by
        rw [← coord]
        exact chart_power_regular A h t (B r) _ (idx r) (piv r) (cuts r) (nz r) (covers r)
          (refineChart r) n y hy
  obtain ⟨m,C,nC,ok⟩ := patchCut A h t H mem r (hn r) p np reg
  exact ⟨m,C,nC,fun i v hv => valid i v (ok i v hv).1 (ok i v hv).2⟩

variable {n : ℕ} (test : Formula K (Fin n) → Bool) (P : Fin l → FractionPair K n)
  (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
  (hx : ∀ i, representsFraction v (P i) (H i).1)
include hz hx in
theorem affineStep_code (b c : ℕ) (T : J → S × (∀ j, A j))
    (ht : ∀ j, T j ∈ tupleSpace A h t (b,-1)) (units : ∀ j, IsUnit ((T j).2 j)) (N : ℤ) :
    let sol := solve b c T ht units N
    let aux := affineStep A h t H mem hn B coord idx piv cuts nz covers refineChart solve b c T ht units N
    ∃ ph : ∃ p, patchCutCheck test P sol.1 sol.2.val p = true,
      (⟨aux.1,aux.2.val⟩ : Σ k : ℕ, (Fin k → Fin l) → K) =
        patchCutCode test P sol.1 sol.2.val ph := by
  unfold affineStep
  generalize solve b c T ht units N = z
  rcases z with ⟨r,p,np,valid⟩
  have reg (n : ℕ) (y) (hy : y ∈ chartSpace A h t (n,0)) :
      y / (H r).1 ^ n ∈ Algebra.adjoin K (Set.range fun i => (H i).1 / (H r).1) := by
    rw [← coord]
    exact chart_power_regular A h t (B r) _ (idx r) (piv r) (cuts r) (nz r) (covers r)
      (refineChart r) n y hy
  obtain ⟨ph,eq⟩ := patchCutCode_correct test P r p v hz A h t H mem (hn r) hx np reg
  refine ⟨ph,?_⟩
  dsimp only at eq ⊢
  generalize patchCut A h t H mem r (hn r) p np reg = y at eq ⊢
  rcases y with ⟨m,C,nC,ok⟩
  exact eq
end Q473Plus.Effect.Payload
