import Q473Plus.Effect.RegularOutput
import Q473Plus.Effect.ErasedDirectThreshold
namespace Q473Plus.Effect.Payload
open Atlas
open Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω X J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] [TopologicalSpace X]  [PreirreducibleSpace X]
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 2400000 in
theorem directOutput [DecidableEq K] [DecidableEq S] [Encodable K]
    {q : ℕ} (b₀ : Module.Basis (Fin q) ℤ (𝓞 K))
    (M : Fin q → Matrix (Fin q) (Fin q) ℤ)
    (table : ∀ i, M i = Algebra.leftMulMatrix b₀ (b₀ i))
    (A : J → Subalgebra K S) [∀ j, IsIntegrallyClosed (A j)] [∀ j, IsFractionRing (A j) S]
    {ar : J → ℕ} (gens : ∀ j, Fin (ar j) → A j)
    (generates : ∀ j, Algebra.adjoin K (Set.range (gens j)) = ⊤)
    (h t : J → Sˣ) (i : X → J) (ev : ∀ x, A (i x) →ₐ[K] Ω)
    (rational : X → Prop) (rat : ∀ x : {x // rational x}, A (i x.val) →ₐ[K] K)
    (compat : ∀ x : {x // rational x}, ∀ u, ev x.val u = algebraMap K Ω (rat x u))
    (j₀ : J) (cover : ∀ v : A j₀ →ₐ[K] Ω, ∃ x, ∃ e : j₀ = i x,
      ∀ u : A j₀, ev x (e ▸ u) = v u)
    (closed : ∀ d, ∀ s ∈ tupleSpace A h t d, IsClosed {x | tupleEval A (i x) (ev x) s = 0})
    (H : Fin l → S × (∀ j, A j))
    (mem : ∀ q, H q ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (f : J → Sˣ) (δ : J → ℕ)
    (ratios : ∀ j q, (f j : S) * (h q : S)^(δ j) ∈ A q)
    (unit : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
    (overlap : ∀ j q, (t j : S) / (t q : S) ∈
      Algebra.adjoin K (insert (((f j : S) * (h q : S)^(δ j))⁻¹) (A q : Set S)))
    (hn : ∀ j, (H j).1 ≠ 0)
    (regular : ∀ m : ℕ, ∀ v ∈ chartSpace A h t (m,0), ∀ q,
      v / (H q).1^m ∈ Algebra.adjoin K ((fun z => z / (H q).1) ''
        (Submodule.span K (Set.range (fun j => (H j).1)) : Set S)))
    (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0) (j : Fin l)

    {n : ℕ} (test : Formula K (Fin n) → Bool) (genCode : ∀ j, Fin (ar j) → FractionPair K n)
    (hCode tCode : J → FractionPair K n) (P : Fin l → FractionPair K n)
    (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (hg : ∀ j i, representsFraction v (genCode j i) (gens j i : S))
    (hh : ∀ j, representsFraction v (hCode j) (h j : S))
    (ht : ∀ j, representsFraction v (tCode j) (t j : S))
    (hx : ∀ i, representsFraction v (P i) (H i).1) :
    let result := (erasedDirectThreshold b₀ M table A gens generates h t i ev rational rat compat
      j₀ cover closed H mem pivot f δ ratios unit overlap hn regular big j).val
    let G := fun j => chartEnumCode (genCode j)
    let F := chartFactorCode test hCode tCode
    ∃ ah : ∃ p, auxCheck test G F j₀ p = true,
    ∃ th : ∃ p, twistCheck test G F j₀ p = true,
      let ac := auxCode test G F j₀ ah
      let tc := twistCode test G F j₀ th
      let Y := fun j => (tc.2 j).1
      ∃ hit : ∃ p, targetCheck test tc.1 ac.1 P ac.2.1 Y p = true,
        result.1 = tc.1 ∧
        targetOutput test P ac.2.1 Y M tc.1 ac.1 hit =
          (result.2.1,result.2.2.1) ∧
        representsFraction v ac.2.1 result.2.2.2.1.1 ∧
        (∀ i, representsFraction v (ac.2.2 i) (result.2.2.2.1.2 i : S)) ∧
        ∀ j, representsFraction v (Y j) (result.2.2.2.2 j).1 ∧
          ∀ i, representsFraction v ((tc.2 j).2 i) ((result.2.2.2.2 j).2 i : S) := by
  intro result G F
  obtain ⟨ah,th,hit,_,hb,hout,hs,hl,hT⟩ := regularOutput test genCode hCode tCode j₀ P M v hz
    A h t gens hg hh ht generates H mem regular hx hn big
    (all_twist_units A h t H mem pivot (twist_units A h t f δ ratios unit overlap))
  exact ⟨ah,th,hit,hb,hout,hs,hl,hT⟩
end Q473Plus.Effect.Payload
