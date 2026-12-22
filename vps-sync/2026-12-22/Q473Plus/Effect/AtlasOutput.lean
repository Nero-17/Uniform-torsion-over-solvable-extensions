import Q473Plus.Effect.ErasedAtlasEquation
import Q473Plus.Effect.GeneratedOutput
import Q473Plus.Effect.EquationBind
import Q473Plus.Effect.CutProduct
namespace Q473Plus.Effect.Payload
open Atlas
open Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] 
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 6000000 in
theorem atlasOutput (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [DecidableEq K] [DecidableEq S] [Encodable K]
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
    (solve : ∀ b c : ℕ, ∀ T : J → S × (∀ j, A j),
      (∀ j, T j ∈ tupleSpace A h t (b,-1)) → (∀ j, IsUnit ((T j).2 j)) →
      ∀ N : ℤ, Σ m : ℕ, {C : (Fin m → Fin l) → K //
        (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
        ∀ j, ∀ v₀ : A j →ₐ[K] K,
          let v := tupleEval A j v₀
          v (projectiveCut A H C) ≠ 0 →
          let height := logHeight (fun w : Fin (b+c) → Fin l => ∏ k, v (H (w k))) -
            logHeight (fun p : J × Fin l => v (T p.1) * v (H p.2)^c)
          height / Module.finrank ℚ K ≤ (height / Module.finrank ℚ K)/2 +
            Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N})
    {n : ℕ} (test : Formula K (Fin n) → Bool) (genCode : ∀ j, Fin (ar j) → FractionPair K n)
    (hCode tCode : J → FractionPair K n) (P : Fin l → FractionPair K n)
    (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (hg : ∀ j i, representsFraction v (genCode j i) (gens j i : S))
    (hh : ∀ j, representsFraction v (hCode j) (h j : S))
    (ht : ∀ j, representsFraction v (tCode j) (t j : S))
    (hx : ∀ i, representsFraction v (P i) (H i).1) :
    let data := erasedGeneratedThreshold Ω b₀ M table A gens generates h t j₀ H mem pivot f δ
      ratios unit overlap hn B coord idx piv cuts nz covers refineChart big j
    let sol := solve data.val.2.1 data.val.2.2.1 data.val.2.2.2.2.2
      data.property.2.1 data.property.2.2.1 data.val.2.2.2.1
    let result := erasedAtlasEquation Ω b₀ M table A gens generates h t j₀ H mem pivot f δ
      ratios unit overlap hn B coord idx piv cuts nz covers refineChart big j solve
    let G := fun j => chartEnumCode (genCode j)
    let F := chartFactorCode test hCode tCode
    ∃ ah : ∃ p, auxCheck test G F j₀ p = true,
      let ac := auxCode test G F j₀ ah
      let grade : ℤ × ℤ := ((-1:ℤ),(ac.1:ℤ)) + ((sol.1:ℤ),(0:ℤ))
      let W := FractionPair.mul ac.2.1 (cutCode P sol.2.val)
      ∃ hit : ∃ p, twistCheck test G F j₀ p = true,
        let c := untwistGeneric test G F j₀ grade (P j) W hit
        ∃ ok : ∃ p, equationCheck test c.1 P c.2 j p = true,
          (⟨result.1,result.2.val⟩ : Σ k : ℕ, (Fin k → Fin l) → K) = equationOutput test c.1 P c.2 j ok := by
  intro data sol result G F
  obtain ⟨ah,_,_,ha,_,_,hs,_,_⟩ := generatedOutput Ω b₀ M table A gens generates h t j₀ H mem pivot f δ
    ratios unit overlap hn B coord idx piv cuts nz covers refineChart big j test genCode hCode tCode P v hz hg hh ht hx
  letI := sectionTopology A h t Ω
  haveI : Algebra.FiniteType K (A j₀) := chart_finite (gens j₀) (generates j₀)
  let a := data.val.1
  let s := data.val.2.2.2.2.1
  let proof := data.property
  let C := sol.2.val
  let hC := sol.2.property
  let m := sol.1
  let p := projectiveCut A H C
  let enum := fun i => chartEnum (K := K) (gens i)
  have onto : ∀ i, Function.Surjective (enum i) := fun i => chartEnum_onto (gens i) (generates i)
  let grade : ℤ × ℤ := ((-1:ℤ),(a:ℤ)) + ((m:ℤ),(0:ℤ))
  have hgrade : s*p ∈ tupleSpace A h t grade :=
    tuple_mul A h t _ _ (Submodule.mul_mem_mul proof.1.2.1 (projectiveCut_mem A h t H mem C))
  have good : (s*p).1 ≠ 0 ∧ ∀ i, ∀ v : A i →ₐ[K] K, v ((s*p).2 i) = 0 := by
    obtain ⟨ha,hs,ns⟩ := proof.1
    have np : p.1 ≠ 0 := by
      change (AlgHom.fst K S (∀ j, A j)) (projectiveCut A H C) ≠ 0
      simp only [projectiveCut,map_sum,map_smul,map_prod]
      exact hC.1
    have n : s.1 ≠ 0 := fun bad => ns (tuple_injective A h t _ hs (Submodule.zero_mem _) bad)
    have hp := projectiveCut_mem A h t H mem C
    refine ⟨mul_ne_zero n np,?_⟩
    let E := {x : ChartPoint A Ω | sectionAtPoint A x p = 0}
    have ne : Eᶜ.Nonempty := section_nonempty A h t Ω j₀ _ p hp np
    have all := proof.2.2.2 E (zero_closed A h t Ω _ p hp) ne (by
      intro k v hv
      apply hC.2 k v
      intro bad
      apply hv
      change algebraMap K Ω (v (p.2 k)) = 0
      rw [show v (p.2 k) = 0 from bad,map_zero])
    intro k v
    have hit := all.2.2 (show (⟨k,(Algebra.ofId K Ω).comp v⟩ : ChartPoint A Ω) ∈
      {x : ChartPoint A Ω | ∃ w : A x.1 →ₐ[K] K, x.2 = (Algebra.ofId K Ω).comp w} from ⟨v,rfl⟩)
    change v (s.2 k * p.2 k) = 0
    rw [map_mul,mul_eq_zero]
    exact hit.imp (fun bad => (map_eq_zero_iff (algebraMap K Ω) (algebraMap K Ω).injective).mp bad)
      (fun bad => (map_eq_zero_iff (algebraMap K Ω) (algebraMap K Ω).injective).mp bad)
  have step := untwistEquation test P j v hz A h t H mem (hn j) hx G F j₀ enum
    (fun j => chartEnumCode_correct v (A j) (gens j) (genCode j) (hg j))
    (chartFactorCode_rep hz hh ht) onto
    (all_twist_units A h t H mem pivot (twist_units A h t f δ ratios unit overlap))
    (s*p) good.1 good.2 grade hgrade (by simp [grade])
    _ (cutProduct_rep (A := A) (H := H) (s := s) hx hs C)
  refine ⟨ah,?_⟩
  dsimp only
  rw [← ha]
  apply step
  rw [← coord]
  apply chart_power_regular A h t (B j) _ (idx j) (piv j) (cuts j) (nz j) (covers j)
    (refineChart j)
  rw [← tuple_generic]
  exact ⟨_,(eliminateTwist A h t H j₀ j mem (hn j) enum onto
    (all_twist_units A h t H mem pivot (twist_units A h t f δ ratios unit overlap))
    (s*p) good.1 good.2 grade hgrade (by simp [grade])).2.property.1,rfl⟩
end Q473Plus.Effect.Payload
