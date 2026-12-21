import HilbertNormalTable

namespace Q473Plus.Effect.Payload.HilbertBoundedCode
open scoped BigOperators

theorem pivot_span_coefficients473 {L X J : Type} [Field L] [Fintype J]
    (cone : Set X) (normal : J → X → L) (pivot : X → L) :
    (fun x : cone => pivot x.val) ∈
        Submodule.span L (Set.range (fun i => fun x : cone => normal i x.val)) ↔
      ∃ a : J → L, ∀ x ∈ cone, pivot x = ∑ i, a i * normal i x := by
  classical
  constructor
  · intro h
    have aux : ∀ f : cone → L,
        f ∈ Submodule.span L (Set.range (fun i => fun x : cone => normal i x.val)) →
        ∃ a : J → L, ∀ x : cone, f x = ∑ i, a i * normal i x.val := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨j, rfl⟩ := hf
        refine ⟨fun i => if i = j then 1 else 0, ?_⟩
        intro x
        simp
      | zero => exact ⟨fun _ => 0, by intro x; simp⟩
      | add f g _ _ ihf ihg =>
        obtain ⟨a, ha⟩ := ihf
        obtain ⟨b, hb⟩ := ihg
        refine ⟨fun i => a i + b i, ?_⟩
        intro x
        simp only [Pi.add_apply, ha x, hb x, add_mul, Finset.sum_add_distrib]
      | smul c f _ ih =>
        obtain ⟨a, ha⟩ := ih
        refine ⟨fun i => c * a i, ?_⟩
        intro x
        simp only [Pi.smul_apply, smul_eq_mul, ha x, Finset.mul_sum, mul_assoc]
    obtain ⟨a, ha⟩ := aux _ h
    exact ⟨a, fun x hx => ha ⟨x, hx⟩⟩
  · rintro ⟨a, ha⟩
    have heq : (fun x : cone => pivot x.val) =
        ∑ i, a i • (fun x : cone => normal i x.val) := by
      funext x
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ha x.val x.property
    rw [heq]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

theorem Table.unique_reads_of_span473 {L I : Type} [Field L] {arity : I → Type} {n r : ℕ}
    (T : Table L I arity n r) (S : ∀ i, Set (arity i → Fin r → L))
    (span : ∀ j, T.entry j ≠ none →
      let C := S (T.component j)
      let B := T.basis j C
      (fun x : C => T.eval j (T.source j) x.val) ∈
        Submodule.span L (Set.range (fun l : ↥B => fun x : C => T.eval j l.val x.val))) :
    ∃! x, T.reads S x := by
  classical
  have row : ∀ j, ∃ y : L,
      let C := S (T.component j)
      let B := T.basis j C
      match T.entry j with
      | none => y = if T.source j ∈ B then 1 else 0
      | some k => ∃ a : ↥B → L,
          (∀ v ∈ C, T.eval j (T.source j) v = ∑ l : ↥B, a l * T.eval j l.val v) ∧
          y = if hk : k ∈ B then a ⟨k,hk⟩ else 0 := by
    intro j
    dsimp only
    cases he : T.entry j with
    | none => exact ⟨_, rfl⟩
    | some k =>
      obtain ⟨a, ha⟩ := (pivot_span_coefficients473 (S (T.component j))
        (fun l : ↥(T.basis j (S (T.component j))) => T.eval j l.val)
        (T.eval j (T.source j))).mp (span j (by simp [he]))
      exact ⟨_, a, ha, rfl⟩
  have reads : T.reads S (fun j => Classical.choose (row j)) :=
    fun j => Classical.choose_spec (row j)
  exact ⟨_, reads, fun _ hz => T.functional hz reads⟩

end Q473Plus.Effect.Payload.HilbertBoundedCode
