import Q473Plus.Effect.ChartPowerRegular
namespace Q473Plus.Effect
open Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω X J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] [TopologicalSpace X]  [PreirreducibleSpace X]
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 500000 in
def refinedThreshold [DecidableEq K] [DecidableEq S] [Encodable K]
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
  refine directThreshold b₀ M table A gens generates h t i ev rational rat compat j₀ cover
    closed H mem pivot f δ ratios unit overlap hn ?_ z hz u hu he j can forms
  intro m v hv q
  have sub : B q ≤ Algebra.adjoin K ((fun z => z / (H q).1) ''
      (Submodule.span K (Set.range (fun j => (H j).1)) : Set S)) := by
    rw [coord]
    apply Algebra.adjoin_mono
    rintro _ ⟨k,rfl⟩
    exact ⟨_,Submodule.subset_span ⟨k,rfl⟩,rfl⟩
  exact sub (chart_power_regular A h t (B q) _ (idx q) (piv q) (cuts q) (nz q)
    (covers q) (refineChart q) m v hv)
end Q473Plus.Effect
