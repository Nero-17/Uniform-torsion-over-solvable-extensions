import Q473Plus.Effect.RegularOutput
import Q473Plus.Effect.ChartPowerRegular
namespace Q473Plus.Effect.Payload
open Atlas Filter
variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Fintype J] [Encodable J] [DecidableEq J]
    [Encodable K] [NumberField K] [DecidableEq K] {l n r : ℕ} {m : J → ℕ}
    (test : Formula K (Fin n) → Bool) (genCode : ∀ j, Fin (m j) → FractionPair K n)
    (hCode tCode : J → FractionPair K n) (j₀ : J)
    (X : Fin l → FractionPair K n)
    (M : Fin r → Matrix (Fin r) (Fin r) ℤ)
    [DecidableEq S] (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra K S) (h t : J → Sˣ) (gens : ∀ j, Fin (m j) → A j)
    (hg : ∀ j i, representsFraction v (genCode j i) (gens j i : S))
    (hh : ∀ j, representsFraction v (hCode j) (h j : S))
    (ht : ∀ j, representsFraction v (tCode j) (t j : S))
    (generates : ∀ j, Algebra.adjoin K (Set.range (gens j)) = ⊤)
    (P : Fin l → S × (∀ j, A j))
    (mem : ∀ i, P i ∈ tupleSpace A h t (1,0))
    (B : Fin l → Subalgebra K S)
    (coord : ∀ q, B q = Algebra.adjoin K (Set.range fun j => (P j).1 / (P q).1))
    {I : Fin l → Type} (idx : ∀ q, I q → J)
    (piv : ∀ q j, (P q).1 = (↑(h (idx q j)) : S)⁻¹)
    (cuts : ∀ q, I q → B q) (nz : ∀ q j, (cuts q j : S) ≠ 0)
    (covers : ∀ q, Ideal.span (Set.range (cuts q)) = ⊤)
    (refineChart : ∀ q j, A (idx q j) ≤
      Algebra.adjoin K (insert (cuts q j : S)⁻¹ (B q : Set S)))
    (hx : ∀ i, representsFraction v (X i) (P i).1)
    (hn : ∀ i, (P i).1 ≠ 0)
    (big : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0)
    (units : ∀ᶠ b : ℕ in atTop, ∀ j, ∃ u ∈ tupleSpace A h t (b,-1), IsUnit (u.2 j))


include coord piv nz covers refineChart in
theorem refinedOutputRegular :
        ∀ m : ℕ, ∀ u ∈ chartSpace A h t (m,0), ∀ q,
      u / (P q).1^m ∈ Algebra.adjoin K ((fun z => z / (P q).1) ''
        (Submodule.span K (Set.range (fun i => (P i).1)) : Set S)) := by
  intro m v hv q
  have sub : B q ≤ Algebra.adjoin K ((fun z => z / (P q).1) ''
      (Submodule.span K (Set.range (fun j => (P j).1)) : Set S)) := by
    rw [coord]
    apply Algebra.adjoin_mono
    rintro _ ⟨k,rfl⟩
    exact ⟨_,Submodule.subset_span ⟨k,rfl⟩,rfl⟩
  exact sub (chart_power_regular A h t (B q) _ (idx q) (piv q) (cuts q) (nz q)
    (covers q) (refineChart q) m v hv)

include hz hg hh ht hx in
set_option maxHeartbeats 1000000 in
theorem refinedOutput :
    let regular := refinedOutputRegular A h t P B coord idx piv cuts nz covers refineChart
    let H := fun i => (P i).1
    let enum := fun j => chartEnum (K := K) (R := ↥(A j)) (gens j)
    let onto : ∀ j, Function.Surjective (enum j) := fun j => chartEnum_onto (gens j) (generates j)
    let G := fun j => chartEnumCode (genCode j)
    let F := chartFactorCode test hCode tCode
    let aux := auxiliaryScan A h t enum onto j₀ big
    let tw := twistScan A h t enum j₀ onto units
    let T := fun j => (tw.2.val j).val
    let s := aux.val.2
    let a := aux.val.1
    let b := tw.1
    let reg := targetRegular A h t P mem regular s T (a := a) (b := b) aux.property.2.1 (fun j => (tw.2.val j).property)
    let sol := targetScan (K := K) (b := b) aux.property.1 H hn s.1 (fun j => (T j).1) reg
    ∃ ah : ∃ p, auxCheck test G F j₀ p = true,
    ∃ th : ∃ p, twistCheck test G F j₀ p = true,
      let ac := auxCode test G F j₀ ah
      let tc := twistCode test G F j₀ th
      let Y := fun j => (tc.2 j).1
      ∃ hit : ∃ p, targetCheck test tc.1 ac.1 X ac.2.1 Y p = true,
        a = ac.1 ∧ b = tc.1 ∧
        targetOutput test X ac.2.1 Y M tc.1 ac.1 hit =
          (sol.1,targetThreshold (a := a) (b := b) (c := sol.1) sol.2.val M) ∧
        representsFraction v ac.2.1 s.1 ∧
        (∀ i, representsFraction v (ac.2.2 i) (s.2 i : S)) ∧
        ∀ j, representsFraction v (Y j) (T j).1 ∧
          ∀ i, representsFraction v ((tc.2 j).2 i) ((T j).2 i : S) := by
  intro regular
  exact regularOutput test genCode hCode tCode j₀ X M v hz A h t gens hg hh ht
    generates P mem regular hx hn big units
end Q473Plus.Effect.Payload

