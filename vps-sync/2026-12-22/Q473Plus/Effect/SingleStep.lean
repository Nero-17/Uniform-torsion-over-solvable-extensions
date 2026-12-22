import Q473Plus.Effect.ErasedAffineSolver
import Q473Plus.Effect.PortalBind
import Q473Plus.Effect.ErasedSingleChartSolver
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
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (hn : ∀ j, (H j).1 ≠ 0)
    (B : Fin l → Subalgebra K S)
    (coord : ∀ q, B q = Algebra.adjoin K (Set.range fun j => (H j).1 / (H q).1))
    {I : Fin l → Type} (idx : ∀ q, I q → J)
    (cuts : ∀ q, I q → B q) (nz : ∀ q j, (cuts q j : S) ≠ 0)
    (refineChart : ∀ q j, A (idx q j) ≤
      Algebra.adjoin K (insert (cuts q j : S)⁻¹ (B q : Set S)))
    (j : Fin l)
    (r : I j)
    (solve : ∀ b c : ℕ, ∀ T : J → S × (∀ j, A j),
      (∀ j, T j ∈ tupleSpace A h t (b,-1)) → (∀ j, IsUnit ((T j).2 j)) →
      ∀ N : ℤ, {w : A (idx j r) // w ≠ 0 ∧
        ∀ v : A (idx j r) →ₐ[K] K, v w ≠ 0 →
          let height := pairHeight A H T b c (idx j r) v
          height / Module.finrank ℚ K ≤ (height / Module.finrank ℚ K)/2 +
            Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N})

include coord nz refineChart hn mem pivot solve in
def singleStep : ∀ b c : ℕ, ∀ T : J → S × (∀ j, A j),
      (∀ j, T j ∈ tupleSpace A h t (b,-1)) → (∀ j, IsUnit ((T j).2 j)) →
      ∀ N : ℤ, Σ q : Fin l, {p : Atlas.Formula K (Fin l) //
        chartExpression (fun i => (H i).1 / (H q).1) p ≠ 0 ∧
        ∀ j, ∀ v₀ : A j →ₐ[K] K,
          let v := tupleEval A j v₀
          v (H q) ≠ 0 → chartExpression (fun i => v (H i) / v (H q)) p ≠ 0 →
          let height := logHeight (fun w : Fin (b+c) → Fin l => ∏ k, v (H (w k))) -
            logHeight (fun p : J × Fin l => v (T p.1) * v (H p.2)^c)
          height / Module.finrank ℚ K ≤ (height / Module.finrank ℚ K)/2 +
            Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N} := by
  intro b c T ht units N
  obtain ⟨w,nw,valid⟩ := solve b c T ht units N
  let P := fun height : ℝ => height / Module.finrank ℚ K ≤ (height / Module.finrank ℚ K)/2 +
    Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N
  obtain ⟨p,np,ok⟩ := onePatch A h t H T mem pivot ht units c j (hn j) (B j) (coord j)
    (cuts j r) (nz j r) (idx j r) (refineChart j r) w nw P valid
  exact ⟨j,p,np,ok⟩

variable {n : ℕ} (test : Formula K (Fin n) → Bool) (P : Fin l → FractionPair K n)
  (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
  (hx : ∀ i, representsFraction v (P i) (H i).1)
include hz hx in
theorem singleStep_code (b c : ℕ) (T : J → S × (∀ j, A j))
    (ht : ∀ j, T j ∈ tupleSpace A h t (b,-1)) (units : ∀ j, IsUnit ((T j).2 j)) (N : ℤ)
    (U W : FractionPair K n) (hu : representsFraction v U (cuts j r : S))
    (hw : representsFraction v W ((solve b c T ht units N).val : S)) :
    let X := fun i => FractionPair.div test (P i) (P j)
    let out := singleStep A h t H mem pivot hn B coord idx cuts nz refineChart j r solve b c T ht units N
    ∃ hit : ∃ z, portalFractionCheck test X U W z = true,
    ∃ ok : ∃ p, portalUnitCheck test X U p = true,
      out.1 = j ∧ out.2.val = .mul (portalScan (portalFractionCheck test X U W) hit).2
        (expressionScan (portalUnitCheck test X U) ok) := by
  unfold singleStep
  generalize solve b c T ht units N = z at hw ⊢
  rcases z with ⟨w,nw,valid⟩
  let X := fun i => FractionPair.div test (P i) (P j)
  let pred := fun height : ℝ => height / Module.finrank ℚ K ≤ (height / Module.finrank ℚ K)/2 +
    Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N
  obtain ⟨hit,ok,e⟩ := onePatchBind test X U W v hz A h t H T mem pivot ht units c j (hn j)
    (B j) (coord j) (cuts j r) (nz j r) (idx j r) (refineChart j r) w nw pred valid
    (fun k => FractionPair.div_rep hz (hx k) (hx j)) hu hw
  refine ⟨hit,ok,?_⟩
  dsimp only
  generalize onePatch A h t H T mem pivot ht units c j (hn j) (B j) (coord j)
    (cuts j r) (nz j r) (idx j r) (refineChart j r) w nw pred valid = y at e ⊢
  rcases y with ⟨p,np,good⟩
  exact ⟨rfl,e⟩
end Q473Plus.Effect.Payload
