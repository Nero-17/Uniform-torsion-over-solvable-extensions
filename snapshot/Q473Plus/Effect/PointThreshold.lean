import Q473Plus.Effect.ChartTopology
namespace Q473Plus.Effect
open Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] 
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 500000 in
def pointThreshold (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [DecidableEq K] [DecidableEq S] [Encodable K]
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
    : {out : ℕ × ℕ × ℤ × (S × (∀ j, A j)) × (J → S × (∀ j, A j)) //
      let (b,c,N,s,T) := out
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
  let computation := absoluteThreshold b₀ M table A gens generates h t
    (fun x : ChartPoint A Ω => x.1) (fun x => x.2) (fun _ => False) (fun x => x.property.elim)
    (fun x _ => x.property.elim)
    j₀ (fun v => ⟨⟨j₀,v⟩,rfl,fun _ => rfl⟩) (zero_closed A h t Ω)
    H mem pivot f δ ratios unit overlap hn B coord idx piv cuts nz covers
    refineChart z hz u hu he j can forms
  refine ⟨computation.val,?_⟩
  let result := absoluteThreshold b₀ M table A gens generates h t
    (fun x : ChartPoint A Ω => x.1) (fun x => x.2) rat (fun x => x.property.choose)
    (fun x u => DFunLike.congr_fun x.property.choose_spec u)
    j₀ (fun v => ⟨⟨j₀,v⟩,rfl,fun _ => rfl⟩) (zero_closed A h t Ω)
    H mem pivot f δ ratios unit overlap hn B coord idx piv cuts nz covers
    refineChart z hz u hu he j can forms
  have same : computation.val = result.val := rfl
  rw [same]
  obtain ⟨⟨b,c,N,s,T⟩,proof⟩ := result

  intro E ce ne bound
  refine proof E ce ne ?_
  intro x hx
  apply bound x.val.1 x.property.choose
  rw [← x.property.choose_spec]
  exact hx
end Q473Plus.Effect
