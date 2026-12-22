import Q473Plus.Effect.RefinedOutput
import Q473Plus.Effect.ErasedGeneratedThreshold
namespace Q473Plus.Effect.Payload
open Atlas
open Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] 
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 2800000 in
theorem generatedOutput (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [DecidableEq K] [DecidableEq S] [Encodable K]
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
    (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0) (j : Fin l)
    {n : ℕ} (test : Formula K (Fin n) → Bool) (genCode : ∀ j, Fin (ar j) → FractionPair K n)
    (hCode tCode : J → FractionPair K n) (P : Fin l → FractionPair K n)
    (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (hg : ∀ j i, representsFraction v (genCode j i) (gens j i : S))
    (hh : ∀ j, representsFraction v (hCode j) (h j : S))
    (ht : ∀ j, representsFraction v (tCode j) (t j : S))
    (hx : ∀ i, representsFraction v (P i) (H i).1) :
    let result := (erasedGeneratedThreshold Ω b₀ M table A gens generates h t j₀ H mem pivot f δ
      ratios unit overlap hn B coord idx piv cuts nz covers refineChart big j).val
    let G := fun j => chartEnumCode (genCode j)
    let F := chartFactorCode test hCode tCode
    ∃ ah : ∃ p, auxCheck test G F j₀ p = true,
    ∃ th : ∃ p, twistCheck test G F j₀ p = true,
      let ac := auxCode test G F j₀ ah
      let tc := twistCode test G F j₀ th
      let Y := fun j => (tc.2 j).1
      ∃ hit : ∃ p, targetCheck test tc.1 ac.1 P ac.2.1 Y p = true,
        let out := targetOutput test P ac.2.1 Y M tc.1 ac.1 hit
        result.1 = ac.1 ∧ result.2.1 = tc.1 ∧
        (out.1,absoluteCut out.2 (traceDiscriminant M)) =
          (result.2.2.1,result.2.2.2.1) ∧
        representsFraction v ac.2.1 result.2.2.2.2.1.1 ∧
        (∀ i, representsFraction v (ac.2.2 i) (result.2.2.2.2.1.2 i : S)) ∧
        ∀ j, representsFraction v (Y j) (result.2.2.2.2.2 j).1 ∧
          ∀ i, representsFraction v ((tc.2 j).2 i) ((result.2.2.2.2.2 j).2 i : S) := by
  intro result G F
  obtain ⟨ah,th,hit,ha,hb,hout,hs,hl,hT⟩ := refinedOutput test genCode hCode tCode j₀ P M v hz
    A h t gens hg hh ht generates H mem B coord idx piv cuts nz covers refineChart hx hn big
    (all_twist_units A h t H mem pivot (twist_units A h t f δ ratios unit overlap))
  exact ⟨ah,th,hit,ha,hb,congrArg (fun z : ℕ × ℤ => (z.1,absoluteCut z.2 (traceDiscriminant M))) hout,hs,hl,hT⟩
end Q473Plus.Effect.Payload
