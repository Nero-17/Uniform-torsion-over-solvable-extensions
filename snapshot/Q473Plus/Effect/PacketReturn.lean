import Q473Plus.Effect.Packet
namespace Q473Plus.Effect.Payload
open Height Atlas
variable {K S J : Type} [Field K] [NumberField K] [DecidableEq K] [Field S] [Algebra K S]
    [Fintype J] [Encodable J] (A : J → Subalgebra K S)
    {l n : ℕ} (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))
    (α : K) (gen : IntermediateField.adjoin ℚ {α} = ⊤)

noncomputable def listHeight (y : List K) : ℝ := logHeight (fun i : Fin y.length => y.get i)

theorem listHeight_ofFn {d : ℕ} (y : Fin d → K) :
    listHeight (List.ofFn y) = logHeight y := by
  let e : Fin (List.ofFn y).length ≃ Fin d := finCongr List.length_ofFn
  have eq : (fun i : Fin (List.ofFn y).length => (List.ofFn y).get i) = y ∘ e := by
    funext i
    simp [List.get_eq_getElem,e];rfl
  rw [listHeight,eq,logHeight_comp_equiv]

def returnLaw (patch : EqPatch) (p : Packet) (N : ℤ) (out : Cut) : Prop :=
  (∃ (L : Type) (_ : Field L) (_ : Algebra K L) (xs : List L),
    holds patch (algebraMap K L α) xs ∧ eval (algebraMap K L α) xs out.2 ≠ 0) ∧
  ∀ xs : List K, holds patch α xs → eval α xs out.2 ≠ 0 →
    ∀ u ∈ recipeEval α xs p.1.1, ∀ v ∈ recipeEval α xs p.1.2,
      let h := (listHeight u - listHeight v) / Module.finrank ℚ K
      h ≤ (1:ℝ)/2 * h + Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N

def unpack (b c : ℕ) (j : J) (x : Fin n → A j)
    (full : Algebra.adjoin K (Set.range x) = ⊤) (eqs : List (Formula K (Fin n)))
    (rel : relations x eqs) (p : Packet) (hp : realizesPair A H T α b c j x p.1)
    (N : ℤ) (out : Cut) (correct : returnLaw α (equations α gen eqs) p N out) :
    {w : A j // w ≠ 0 ∧ ∀ v : A j →ₐ[K] K, v w ≠ 0 →
      let height := pairHeight A H T b c j v
      height / Module.finrank ℚ K ≤ (height / Module.finrank ℚ K)/2 +
        Real.log (NumberField.discr K).natAbs / Module.finrank ℚ K + N} := by
  refine ⟨evaluateRing α (List.ofFn x) out.2,?_,?_⟩
  · obtain ⟨L,_,_,xs,hx,nz⟩ := correct.1
    exact outside_nonzero α gen x full eqs rel xs hx out.2 nz
  intro v nv
  let xs := List.ofFn (fun i => v (x i))
  have hx := (encoded_patch α gen x full eqs rel xs).mpr ⟨v,rfl⟩
  rw [evaluateRing_map,List.map_ofFn] at nv
  obtain ⟨a,d⟩ := hp K v
  have e := correct.2 xs hx nv _ (Set.mem_singleton_iff.mpr rfl |> a.symm.subset)
    _ (Set.mem_singleton_iff.mpr rfl |> d.symm.subset)
  dsimp only at e ⊢
  rw [listHeight_ofFn,listHeight_ofFn,height_order A H T b c j v] at e
  linarith
end Q473Plus.Effect.Payload
