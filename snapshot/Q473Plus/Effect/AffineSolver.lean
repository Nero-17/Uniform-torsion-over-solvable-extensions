import Q473Plus.Effect.PatchEquation
namespace Q473Plus.Effect
open Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] 
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 500000 in
def affineSolver (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [DecidableEq K] [DecidableEq S] [Encodable K]
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (𝓞 K))
    (M : Fin q → Matrix (Fin q) (Fin q) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix b₀ (b₀ i))
    (A : J → Subalgebra K S) [∀ j, IsIntegrallyClosed (A j)] [∀ j, IsFractionRing (A j) S]
    {ar : J → ℕ} (gens : ∀ j, Fin (ar j) → A j)
    (generates : ∀ j, Algebra.adjoin K (Set.range (gens j)) = ⊤)
    (h t : J → Sˣ) (j₀ : J)
    (H : Fin l → S × (∀ j, A j))
    (mem : ∀ q, H q ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (f : J → Sˣ) (δ : J → ℕ)
    (ratios : ∀ j q, (f j : S) * (h q : S)^(δ j) ∈ A q)
    (unit : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
    (overlap : ∀ j q, (t j : S) / (t q : S) ∈
      Algebra.adjoin K (insert (((f j : S) * (h q : S)^(δ j))⁻¹) (A q : Set S)))
    (hn : ∀ j, (H j).1 ≠ 0)
    (B : Fin l → Subalgebra K S)
    (coord : ∀ q, B q = Algebra.adjoin K (Set.range fun j => (H j).1 / (H q).1))
    {I : Fin l → Type} (idx : ∀ q, I q → J)
    (piv : ∀ q j, (H q).1 = (↑(h (idx q j)) : S)⁻¹)
    (cuts : ∀ q, I q → B q) (nz : ∀ q j, (cuts q j : S) ≠ 0)
    (covers : ∀ q, Ideal.span (Set.range (cuts q)) = ⊤)
    (refineChart : ∀ q j, A (idx q j) ≤
      Algebra.adjoin K (insert (cuts q j : S)⁻¹ (B q : Set S)))
    {d e : ℕ} (z : Fin d → S) (hz : IsTranscendenceBasis K z)
    (u : S) (hu : u ≠ 0) (he : 0 < e) (j : Fin l)
    (can : ∀ i, u * (t i : S) ^ e ∈ A i)
    (forms : ∀ i q, u * z q * (t i : S) ^ e ∈ A i)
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
    : Σ d : ℕ, {C : (Fin d → Fin l) → K //
      (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
      ∀ j, ∀ v : A j →ₐ[K] K, ∑ w, C w * ∏ i, v ((H (w i)).2 j) = 0} := by
  refine atlasEquation Ω b₀ M table A gens generates h t j₀ H mem pivot f δ ratios unit
    overlap hn B coord idx piv cuts nz covers refineChart z hz u hu he j can forms ?_
  intro b c T ht units N
  obtain ⟨r,p,np,valid⟩ := solve b c T ht units N
  have reg (n : ℕ) (y) (hy : y ∈ chartSpace A h t (n,0)) :
      y / (H r).1 ^ n ∈ Algebra.adjoin K (Set.range fun i => (H i).1 / (H r).1) := by
    rw [← coord]
    exact chart_power_regular A h t (B r) _ (idx r) (piv r) (cuts r) (nz r) (covers r)
      (refineChart r) n y hy
  obtain ⟨m,C,nC,ok⟩ := patchCut A h t H mem r (hn r) p np reg
  exact ⟨m,C,nC,fun i v hv => valid i v (ok i v hv).1 (ok i v hv).2⟩
end Q473Plus.Effect
