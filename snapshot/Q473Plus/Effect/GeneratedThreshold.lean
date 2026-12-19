import Q473Plus.Effect.ChartTopology
namespace Q473Plus.Effect
open Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] 
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 500000 in
def generatedThreshold (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [DecidableEq K] [DecidableEq S] [Encodable K]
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
    : {out : ℕ × ℕ × ℕ × ℤ × (S × (∀ j, A j)) × (J → S × (∀ j, A j)) //
      let (a,b,c,N,s,T) := out
      (0 < a ∧ s ∈ tupleSpace A h t (-1,a) ∧ s ≠ 0) ∧
      (∀ j, T j ∈ tupleSpace A h t (b,-1)) ∧ (∀ j, IsUnit ((T j).2 j)) ∧
      letI := sectionTopology A h t Ω
      ∀ E : Set (ChartPoint A Ω), IsClosed E → Eᶜ.Nonempty →
        (∀ j, ∀ v₀ : A j →ₐ[K] K, (⟨j,(Algebra.ofId K Ω).comp v₀⟩ : ChartPoint A Ω) ∉ E →
          let v := tupleEval A j v₀
          let height := logHeight (fun w : Fin (b+c) → Fin l => ∏ k, v (H (w k))) -
            logHeight (fun p : J × Fin l => v (T p.1) * v (H p.2)^c)
          height / Module.finrank ℚ K ≤ (height / Module.finrank ℚ K)/2 + Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N) →
        IsClosed ({x | sectionAtPoint A x s = 0} ∪ E) ∧
        ({x | sectionAtPoint A x s = 0} ∪ E)ᶜ.Nonempty ∧
        {x | ∃ v : A x.1 →ₐ[K] K, x.2 = (Algebra.ofId K Ω).comp v} ⊆ {x | sectionAtPoint A x s = 0} ∪ E} := by
  letI := sectionTopology A h t Ω
  haveI : Algebra.FiniteType K (A j₀) := chart_finite (gens j₀) (generates j₀)
  haveI := section_irreducible A h t Ω j₀
  let rat : ChartPoint A Ω → Prop := fun x => ∃ v : A x.1 →ₐ[K] K,
    x.2 = (Algebra.ofId K Ω).comp v
  have regular : ∀ m : ℕ, ∀ v ∈ chartSpace A h t (m,0), ∀ q,
      v / (H q).1^m ∈ Algebra.adjoin K ((fun z => z / (H q).1) ''
        (Submodule.span K (Set.range (fun j => (H j).1)) : Set S)) := by
    intro m v hv q
    have sub : B q ≤ Algebra.adjoin K ((fun z => z / (H q).1) ''
        (Submodule.span K (Set.range (fun j => (H j).1)) : Set S)) := by
      rw [coord]
      apply Algebra.adjoin_mono
      rintro _ ⟨k,rfl⟩
      exact ⟨_,Submodule.subset_span ⟨k,rfl⟩,rfl⟩
    exact sub (chart_power_regular A h t (B q) _ (idx q) (piv q) (cuts q) (nz q)
      (covers q) (refineChart q) m v hv)
  let enum := fun j => chartEnum (K := K) (gens j)
  have onto : ∀ j, Function.Surjective (enum j) := fun j => chartEnum_onto (gens j) (generates j)
  have big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0 := by
    obtain ⟨a,ha,s,hs,hreg⟩ := big_section z hz u hu he (fun q => (H q).1) j
      (hn j) A (fun q => (t q : S)) can forms
    exact ⟨a,ha,s,chart_extend A h t (fun q => (H q).1) pivot a s hreg,hs⟩
  let aux := auxiliaryScan A h t enum onto j₀ big
  let a := aux.val.1
  let s := aux.val.2
  have hs : s ∈ tupleSpace A h t (-1,a) := aux.property.2.1
  let twist := twistScan A h t enum j₀ onto
    (all_twist_units A h t H mem pivot (twist_units A h t f δ ratios unit overlap))
  let b := twist.1
  let T := fun j => (twist.2.val j).val
  have ht : ∀ j, T j ∈ tupleSpace A h t (b,-1) := fun j => (twist.2.val j).property
  have reg (k j q) := regular (b*a) (s.1 * ((H k).1 * (T j).1 ^ a)) (by
    rw [← tuple_generic]
    exact ⟨_,target_mem A h t s (H k) (T j) hs (mem k) (ht j),rfl⟩) q
  let sol := targetScan (K := K) (b := b) aux.property.1 (fun k => (H k).1) hn s.1
    (fun j => (T j).1) reg
  let c := sol.1
  let N := targetThreshold (a := a) (b := b) (c := c) sol.2.val M
  refine ⟨(a,b,c,absoluteCut N (traceDiscriminant M),s,T),
    ⟨aux.property.1,hs,aux.property.2.2⟩,ht,twist.2.property,?_⟩
  let result := absoluteThreshold b₀ M table A gens generates h t
    (fun x : ChartPoint A Ω => x.1) (fun x => x.2) rat (fun x => x.property.choose)
    (fun x u => DFunLike.congr_fun x.property.choose_spec u)
    j₀ (fun v => ⟨⟨j₀,v⟩,rfl,fun _ => rfl⟩) (zero_closed A h t Ω)
    H mem pivot f δ ratios unit overlap hn B coord idx piv cuts nz covers
    refineChart z hz u hu he j can forms
  have same : result.val = (b,c,absoluteCut N (traceDiscriminant M),s,T) := rfl
  have proof := result.property
  rw [same] at proof
  intro E ce ne bound
  refine proof E ce ne ?_
  intro x hx
  apply bound x.val.1 x.property.choose
  rw [← x.property.choose_spec]
  exact hx
end Q473Plus.Effect
