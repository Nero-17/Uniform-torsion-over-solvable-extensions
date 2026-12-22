import Q473Plus.Effect.ErasedGeneratedThreshold
namespace Q473Plus.Effect
variable {K S J : Type} [Field K] [Field S] [Algebra K S]
    [Fintype J] [Encodable J] [DecidableEq J] {l : ℕ}

set_option maxHeartbeats 1500000 in
def candidateSections [DecidableEq K] [DecidableEq S] [Encodable K]
    (A : J → Subalgebra K S)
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
    (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0) :
    Σ e b c : ℕ, Σ s : S × (∀ j, A j), Σ W : J → S × (∀ j, A j),
      {U : Fin l × (J × Fin l) → (Fin e → Fin (b+c) → Fin l) → K //
       0 < e ∧ s ∈ tupleSpace A h t (-1,e) ∧ s ≠ 0 ∧
       (∀ j, W j ∈ tupleSpace A h t (b,-1)) ∧ (∀ j, IsUnit ((W j).2 j)) ∧
       ∀ i j q, ∑ w, U (i,j,q) w • (∏ k, ∏ u, (H (w k u)).1) =
         s.1 * ((H i).1 * ((W j).1 * (H q).1 ^ c)^e)} := by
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
  exact ⟨a,b,c,s,T,sol.2.val,aux.property.1,hs,aux.property.2.2,ht,twist.2.property,sol.2.property⟩
end Q473Plus.Effect
