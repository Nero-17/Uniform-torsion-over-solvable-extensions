import Q473Plus.Effect.FiniteChartThreshold
namespace Q473Plus.Effect
variable {K S J : Type} [Field K] [Field S] [Algebra K S]
    [Fintype J] [Encodable J] [DecidableEq S]
    (A : J → Subalgebra K S) (h t : J → Sˣ)
    (enum : ∀ j, ℕ → A j) (onto : ∀ j, Function.Surjective (enum j))

include onto in
def auxiliaryScan (j₀ : J)
    (existsSection : ∃ a : ℕ, 0 < a ∧ ∃ s ∈ chartSpace A h t (-1,a), s ≠ 0) :
    {p : ℕ × (S × (∀ j, A j)) //
      0 < p.1 ∧ p.2 ∈ tupleSpace A h t (-1,p.1) ∧ p.2 ≠ 0} := by
  let sections := fun k => (Encodable.decode (α := J → ℕ) k).getD 0
  let val := fun k j => enum j (sections k j)
  let generic := fun a : ℕ => fun k => (val k j₀ : S) / chartFactor h t (-1,a) j₀
  let valid := fun p : ℕ × ℕ => 0 < p.1 ∧ generic p.1 p.2 ≠ 0 ∧
    ∀ j, generic p.1 p.2 * chartFactor h t (-1,p.1) j = (val p.2 j : S)
  let check := fun p => decide (valid p)
  have hit : ∃ p, check p = true := by
    obtain ⟨a,ha,s,hs,hn⟩ := existsSection
    choose code eq using fun j => onto j ⟨_,hs j⟩
    let k := Encodable.encode code
    have values (j) : (val k j : S) = s * chartFactor h t (-1,a) j := by
      simp only [val,sections,k,Encodable.encodek,Option.getD_some,eq]
    have ge : generic a k = s := by
      unfold generic
      rw [values,mul_div_cancel_right₀ _ (show chartFactor h t (-1,a) j₀ ≠ 0 from Units.ne_zero _)]
    refine ⟨(a,k),decide_eq_true ?_⟩
    change 0 < a ∧ generic a k ≠ 0 ∧ ∀ j, generic a k * _ = _
    rw [ge]
    exact ⟨ha,hn,fun j => (values j).symm⟩
  let sol := certificate Nat.unpair (fun ⟨a,k⟩ => ⟨Nat.pair a k,Nat.unpair_pair a k⟩) check hit
  have ok : valid sol.val := of_decide_eq_true sol.property
  let s := generic sol.val.1 sol.val.2
  have mem : s ∈ chartSpace A h t (-1,sol.val.1) := by
    intro j
    unfold s
    rw [ok.2.2 j]
    exact (val sol.val.2 j).property
  exact ⟨(sol.val.1,tupleMap A h t (-1,sol.val.1) ⟨s,mem⟩),ok.1,
    ⟨⟨s,mem⟩,rfl⟩,fun e => ok.2.1 (congrArg Prod.fst e)⟩
end Q473Plus.Effect
