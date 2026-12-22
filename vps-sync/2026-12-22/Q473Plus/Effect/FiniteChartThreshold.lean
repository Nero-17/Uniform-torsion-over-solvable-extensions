import Q473Plus.Effect.ChartEnumeration
namespace Q473Plus.Effect
open Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω X J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] [TopologicalSpace X] [CompactSpace X] [PreirreducibleSpace X]
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {ι : Type} [Fintype ι] {l : ℕ} {n r rank : ℕ → ℕ}

set_option maxHeartbeats 500000 in
def finiteChartThreshold [DecidableEq K] [DecidableEq S] [Encodable K]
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
    (basis : tupleSpace A h t (1,0) = Submodule.span K (Set.range H))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (f : J → Sˣ) (δ : J → ℕ)
    (ratios : ∀ j q, (f j : S) * (h q : S)^(δ j) ∈ A q)
    (unit : ∀ j, IsUnit (⟨_,ratios j j⟩ : A j))
    (overlap : ∀ j q, (t j : S) / (t q : S) ∈
      Algebra.adjoin K (insert (((f j : S) * (h q : S)^(δ j))⁻¹) (A q : Set S)))
    (w : ∀ b, Fin (r b) → S × (∀ j, A j))
    (span : ∀ b : ℕ, tupleSpace A h t (b,-1) = Submodule.span K (Set.range (w b)))
    (V : Submodule K S) (bv : V = Submodule.span K (Set.range (fun j => (H j).1)))
    (hn : ∀ j, (H j).1 ≠ 0) (y : ι → S) (degree : ι → ℕ)
    (reg : ∀ i j, y i / (H j).1^(degree i) ∈ Algebra.adjoin K ((fun z => z / (H j).1) '' (V : Set S)))
    (gen : ∀ᶠ b : ℕ in atTop, chartSpace A h t (b,0) ≤ ⨆ i, Submodule.span K {y i} * V^(b-degree i))
    (P : ∀ b, Fin (n b) → S × (∀ j, A j))
    (full : ∀ b : ℕ, tupleSpace A h t (b,0) = Submodule.span K (Set.range (P b)))
    (ind : ∀ b, LinearIndependent K (P b))
    {d e : ℕ} (z : Fin d → S) (hz : IsTranscendenceBasis K z)
    (u : S) (hu : u ≠ 0) (he : 0 < e) (j : Fin l)
    (can : ∀ i, u * (t i : S) ^ e ∈ A i)
    (forms : ∀ i q, u * z q * (t i : S) ^ e ∈ A i)
    (D : ∀ a, Fin (rank a) → S × (∀ j, A j))
    (complete : ∀ a : ℕ, tupleSpace A h t (-1,a) = Submodule.span K (Set.range (D a)))
    : {out : ℕ × ℤ × (S × (∀ j, A j)) // ∀ E : Set X, IsClosed E → Eᶜ.Nonempty →
      (∀ x : {x // rational x}, x.val ∉ E →
        logHeight (tupleEval A (i x.val) (rat x) ∘ P out.1) - logHeight (tupleEval A (i x.val) (rat x) ∘ w out.1) ≤
        (logHeight (tupleEval A (i x.val) (rat x) ∘ P out.1) - logHeight (tupleEval A (i x.val) (rat x) ∘ w out.1))/2 +
        Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + out.2.1) →
      IsClosed ({x | tupleEval A (i x) (ev x) out.2.2 = 0} ∪ E) ∧ ({x | tupleEval A (i x) (ev x) out.2.2 = 0} ∪ E)ᶜ.Nonempty ∧
      {x | rational x} ⊆ {x | tupleEval A (i x) (ev x) out.2.2 = 0} ∪ E} := by
  have ft : ∀ j, Algebra.FiniteType K (A j) := fun j => chart_finite (gens j) (generates j)
  let enum := fun j => chartEnum (K := K) (gens j)
  have onto : ∀ j, Function.Surjective (enum j) := fun j => chartEnum_onto (gens j) (generates j)
  have dense : ∀ u : A j₀, (∀ x, ∀ e : j₀ = i x, ev x (e ▸ u) = 0) → u = 0 := by
    intro u hu
    apply affine_separates (K := K) Ω u
    intro v
    obtain ⟨x,e,hv⟩ := cover v
    exact (hv u).symm.trans (hu x e)
  have mem (q) : H q ∈ tupleSpace A h t (1,0) := by rw [basis]; exact Submodule.subset_span ⟨q,rfl⟩
  exact certifiedBigThreshold b₀ M table rational (fun x => tupleEval A (i x.val) (rat x))
    (tupleSpace A h t) (tuple_one A h t) (tuple_mul A h t) H basis
    (fun x => tupleEval A (i x) (ev x)) (tuple_coordinates A h t i ev H mem pivot)
    (tuple_compatible A i ev rational rat compat)
    w span (fun b => coverCode A enum (w b))
    (cover_eventual A enum onto h t w span (all_twist_units A h t H mem pivot
      (twist_units A h t f δ ratios unit overlap)))
    (fun b => cover_sound A enum onto i ev (w b)) (AlgHom.fst K S (∀ j, A j)) V bv hn y degree reg
    (by simp_rw [tuple_generic]; exact gen) P full (m := n)
    (fun b => Fintype.linearCombination K (P b))
    (fun b => (Fintype.range_linearCombination K (P b)).trans (full b).symm)
    (fun b => tuple_linear_inj A h t _ _ (full b) (ind b))
    z hz u hu he j A (fun q => (t q : S)) can forms (tuple_extend A h t H pivot)
    D complete (fun a => closed (-1,a)) (fun a => tuple_faithful A h t i ev j₀ dense (-1,a))
end Q473Plus.Effect
