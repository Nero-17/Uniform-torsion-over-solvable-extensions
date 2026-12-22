import Q473Plus.Effect.HeightRecipe
namespace Q473Plus.Effect
variable {K S J : Type} [Field K] [Field S] [Algebra K S]
    (A : J → Subalgebra K S) (h t : J → Sˣ) {l b : ℕ}
    (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))

def positiveSystem (n : ℕ) (w : Fin n → Fin l) := ∏ i, H (w i)
def negativeSystem (c : ℕ) (z : J × Fin l) := T z.1 * H z.2 ^ c

theorem positive_mem (hh : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (n : ℕ) (w : Fin n → Fin l) :
    positiveSystem A H n w ∈ tupleSpace A h t (n,0) := by
  simpa [positiveSystem] using section_product _ (tuple_one A h t) (tuple_mul A h t)
    Finset.univ (fun i => H (w i)) (1,0) (fun _ => hh _)

theorem negative_mem (hh : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (ht : ∀ i, T i ∈ tupleSpace A h t (b,-1)) (c : ℕ) (z : J × Fin l) :
    negativeSystem A H T c z ∈ tupleSpace A h t (((b+c:ℕ):ℤ),-1) := by
  have pw : H z.2 ^ c ∈ tupleSpace A h t (c,0) := by
    simpa [positiveSystem] using positive_mem A h t H hh c (fun _ => z.2)
  simpa [negativeSystem,Prod.mk_add_mk] using
    tuple_mul A h t _ _ (Submodule.mul_mem_mul (ht z.1) pw)

theorem local_generators (hh : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (units : ∀ j, IsUnit ((T j).2 j)) (n c : ℕ) (j : J) :
    (∃ w, IsUnit ((positiveSystem A H n w).2 j)) ∧
    (∃ z, IsUnit ((negativeSystem A H T c z).2 j)) := by
  obtain ⟨q,hq⟩ := pivot j
  have one : (H q).2 j = 1 := by
    apply Subtype.ext
    rw [section_value_generic A h t _ _ (hh q)]
    simp [chartFactor,hq]
  refine ⟨⟨fun _ => q,?_⟩,⟨(j,q),?_⟩⟩
  · simp [positiveSystem,one]
  · simpa [negativeSystem,one] using units j

theorem canonical_difference (h t : J → Sˣ) (n : ℕ) (j : J) :
    (t j : S) * chartFactor h t (n,-1) j = chartFactor h t (n,0) j := by
  have e := factor_add h t (0,1) (n,-1) j
  simpa [chartFactor,Prod.mk_add_mk] using e.symm
end Q473Plus.Effect
