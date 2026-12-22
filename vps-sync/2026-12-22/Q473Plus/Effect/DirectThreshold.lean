import Q473Plus.Effect.TargetThreshold
namespace Q473Plus.Effect
open Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω X J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] [TopologicalSpace X]  [PreirreducibleSpace X]
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 500000 in
def directThreshold [DecidableEq K] [DecidableEq S] [Encodable K]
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
    {d e : ℕ} (z : Fin d → S) (hz : IsTranscendenceBasis K z)
    (u : S) (hu : u ≠ 0) (he : 0 < e) (j : Fin l)
    (can : ∀ i, u * (t i : S) ^ e ∈ A i)
    (forms : ∀ i q, u * z q * (t i : S) ^ e ∈ A i)
    : {out : ℕ × ℕ × ℤ × (S × (∀ j, A j)) × (J → S × (∀ j, A j)) //
      let (b,c,N,s,T) := out
      ∀ E : Set X, IsClosed E → Eᶜ.Nonempty →
        (∀ x : {x // rational x}, x.val ∉ E →
          let v := tupleEval A (i x.val) (rat x)
          let height := logHeight (fun w : Fin (b+c) → Fin l => ∏ k, v (H (w k))) -
            logHeight (fun p : J × Fin l => v (T p.1) * v (H p.2)^c)
          height ≤ height/2 + Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N) →
        IsClosed ({x | tupleEval A (i x) (ev x) s = 0} ∪ E) ∧
        ({x | tupleEval A (i x) (ev x) s = 0} ∪ E)ᶜ.Nonempty ∧
        {x | rational x} ⊆ {x | tupleEval A (i x) (ev x) s = 0} ∪ E} := by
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
  refine ⟨(b,c,N,s,T),?_⟩
  have ft : Algebra.FiniteType K (A j₀) := chart_finite (gens j₀) (generates j₀)
  have dense : ∀ v : A j₀, (∀ x, ∀ e : j₀ = i x, ev x (e ▸ v) = 0) → v = 0 := by
    intro v hv
    apply affine_separates (K := K) Ω v
    intro φ
    obtain ⟨x,e,hφ⟩ := cover φ
    exact (hφ v).symm.trans (hv x e)
  have nz : ∃ x, tupleEval A (i x) (ev x) s ≠ 0 := by
    by_contra! bad
    exact aux.property.2.2 (tuple_faithful A h t i ev j₀ dense _ s hs bad)
  intro E ce ne vojta
  exact target_exceptional (a := a) (b := b) (c := c) b₀ M table A h t i ev rational rat compat
    H mem pivot s hs aux.property.1 T ht twist.2.property sol.2.val sol.2.property
    _ (closed _ s hs) nz (fun _ hx => hx) E ce ne vojta
end Q473Plus.Effect
