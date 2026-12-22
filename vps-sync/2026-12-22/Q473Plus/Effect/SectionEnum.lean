import Q473Plus.Effect.AuxiliaryScan
namespace Q473Plus.Effect
variable {K S J : Type} [Field K] [Field S] [Algebra K S]
    [Fintype J] [Encodable J] [DecidableEq S]
    (A : J → Subalgebra K S) (h t : J → Sˣ)
    (enum : ∀ j, ℕ → A j) (j₀ : J)

def localCandidate (d : ℤ × ℤ) (k : ℕ) : S × (∀ j, A j) :=
  let code := (Encodable.decode (α := J → ℕ) k).getD 0
  let val := fun j => enum j (code j)
  ((val j₀ : S) / chartFactor h t d j₀,val)

def sectionEnum (d : ℤ × ℤ) (k : ℕ) : tupleSpace A h t d := by
  let v := localCandidate A h t enum j₀ d k
  if e : ∀ j, v.1 * chartFactor h t d j = (v.2 j : S) then
    have mem : v.1 ∈ chartSpace A h t d := by
      intro j
      rw [e j]
      exact (v.2 j).property
    refine ⟨v,⟨⟨v.1,mem⟩,?_⟩⟩
    exact Prod.ext rfl (funext fun j => Subtype.ext (e j))
  else exact 0

theorem sectionEnum_onto (onto : ∀ j, Function.Surjective (enum j)) (d : ℤ × ℤ) :
    Function.Surjective (sectionEnum A h t enum j₀ d) := by
  rintro ⟨_,⟨u,rfl⟩⟩
  choose code eq using fun j => onto j (chartTuple A h t d u j)
  let k := Encodable.encode code
  have hc : localCandidate A h t enum j₀ d k = tupleMap A h t d u := by
    simp only [localCandidate,k,Encodable.encodek,Option.getD_some,eq]
    apply Prod.ext
    · change u.val * chartFactor h t d j₀ / chartFactor h t d j₀ = u.val
      exact mul_div_cancel_right₀ _ (Units.ne_zero _)
    · rfl
  refine ⟨k,Subtype.ext ?_⟩
  unfold sectionEnum
  dsimp only
  split
  · exact hc
  · rename_i bad
    exfalso
    apply bad
    rw [hc]
    exact fun _ => rfl
end Q473Plus.Effect
