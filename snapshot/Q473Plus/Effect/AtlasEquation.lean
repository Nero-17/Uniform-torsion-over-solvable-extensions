import Q473Plus.Effect.ProjectiveEquation
namespace Q473Plus.Effect
open Matrix Filter Height NumberField
open scoped Pointwise
variable {K S Ω J : Type} [Field K] [NumberField K] [Field S] [Algebra K S]
    [Field Ω] [Algebra K Ω] 
    [Fintype J] [Encodable J] [DecidableEq J] [IsAlgClosed Ω] {l : ℕ}

set_option maxHeartbeats 500000 in
def atlasEquation (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [DecidableEq K] [DecidableEq S] [Encodable K]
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
      ∀ N : ℤ, Σ m : ℕ, {C : (Fin m → Fin l) → K //
        (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
        ∀ j, ∀ v₀ : A j →ₐ[K] K,
          let v := tupleEval A j v₀
          v (projectiveCut A H C) ≠ 0 →
          let height := logHeight (fun w : Fin (b+c) → Fin l => ∏ k, v (H (w k))) -
            logHeight (fun p : J × Fin l => v (T p.1) * v (H p.2)^c)
          height / Module.finrank ℚ K ≤ (height / Module.finrank ℚ K)/2 +
            Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N})
    : Σ d : ℕ, {C : (Fin d → Fin l) → K //
      (∑ w, C w • ∏ i, (H (w i)).1 ≠ 0) ∧
      ∀ j, ∀ v : A j →ₐ[K] K, ∑ w, C w * ∏ i, v ((H (w i)).2 j) = 0} := by
  letI := sectionTopology A h t Ω
  haveI : Algebra.FiniteType K (A j₀) := chart_finite (gens j₀) (generates j₀)
  let result := generatedThreshold Ω b₀ M table A gens generates h t j₀ H mem pivot
    f δ ratios unit overlap hn B coord idx piv cuts nz covers refineChart z hz u hu he j can forms
  obtain ⟨⟨a,b,c,N,s,T⟩,proof⟩ := result
  have ht := proof.2.1
  have units := proof.2.2.1
  obtain ⟨m,C,hC⟩ := solve b c T ht units N
  let p := projectiveCut A H C
  let enum := fun i => chartEnum (K := K) (gens i)
  have onto : ∀ i, Function.Surjective (enum i) := fun i => chartEnum_onto (gens i) (generates i)
  let grade : ℤ × ℤ := ((-1:ℤ),(a:ℤ)) + ((m:ℤ),(0:ℤ))
  have hg : s*p ∈ tupleSpace A h t grade :=
    tuple_mul A h t _ _ (Submodule.mul_mem_mul proof.1.2.1 (projectiveCut_mem A h t H mem C))
  suffices good : (s*p).1 ≠ 0 ∧ ∀ i, ∀ v : A i →ₐ[K] K, v ((s*p).2 i) = 0 by
    obtain ⟨r,y,hy,ny,ay⟩ := eliminateTwist A h t H j₀ j mem (hn j) enum onto
      (all_twist_units A h t H mem pivot (twist_units A h t f δ ratios unit overlap))
      (s*p) good.1 good.2 grade hg (by simp [grade])
    refine projectiveEquation A h t H mem j (hn j) y hy ny ay ?_
    rw [← coord]
    apply chart_power_regular A h t (B j) _ (idx j) (piv j) (cuts j) (nz j) (covers j)
      (refineChart j)
    rw [← tuple_generic]
    exact ⟨y,hy,rfl⟩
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
end Q473Plus.Effect
