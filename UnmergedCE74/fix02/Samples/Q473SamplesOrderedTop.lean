import Q473SamplesOrdered

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry
open scoped Classical

theorem projection_ordered_all_prefixes {K α : Type} [Field K]
    (family : α → Payload.GeometricFamily K) (a b : α) (fs : List α)
    (V : ∀ i, Set ↥((family a).powers.W i))
    (base : family b = (family a).powers.basePart V)
    (fibres : ∀ i < fs.length, family (fs[i]?.getD b) = (family a).powers.fibrePart V i)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ (family a).powers.W fs.length,
      z ≫ (family a).powers.q fs.length ≫ (family a).t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ V fs.length)
    (M m : ℕ) (bounds : ∀ i < fs.length, ∀ k, (family (fs[i]?.getD b)).occurs k → k ≤ M)
    (large : M < m) (hm : (family a).occurs m) :
    ∃ (s : Finset ℕ) (op : List ℕ → Prop), m = s.card ∧
      (¬ op [] → (family b).occurs s.card) ∧
      (∀ xs : List ℕ, xs.length < fs.length → (∀ x ∈ xs, x ∈ s) → op xs →
        (family (fs[xs.length]?.getD b)).occurs
          (s.filter (fun x => ¬ op (xs ++ [x]))).card) ∧
      (∀ xs : List ℕ, xs.length = fs.length → (∀ x ∈ xs, x ∈ s) → ¬ op xs) ∧
      (∀ i ≤ fs.length, ∀ u : Fin i → ↥s, ¬ op (List.ofFn (fun j => (u j).val))) ∧
      (family b).occurs m := by
  obtain ⟨s, op, size, exceptional, step, top⟩ :=
    projection_sample_append family a b fs V base fibres avoid m hm
  have down : ∀ d : ℕ, ∀ xs : List ℕ, xs.length + d = fs.length →
      (∀ x ∈ xs, x ∈ s) → ¬ op xs := by
    intro d
    induction d with
    | zero => exact fun xs he => top xs (by simpa using he)
    | succ d ih =>
      intro xs he mem good
      have hi : xs.length < fs.length := by omega
      have small := bounds xs.length hi _ (step xs hi mem good)
      have full : s.filter (fun x => ¬ op (xs ++ [x])) = s := by
        apply Finset.filter_true_of_mem
        intro x hx
        have hlen : (xs ++ [x]).length + d = fs.length := by simp only [List.length_append, List.length_cons, List.length_nil]; omega
        apply ih (xs ++ [x]) hlen
        intro y hy
        rcases List.mem_append.mp hy with h | h
        · exact mem y h
        · have eq : y = x := by simpa using h
          exact eq.symm ▸ hx
      rw [full] at small
      omega
  refine ⟨s, op, size, exceptional, step, top, ?_, ?_⟩
  · intro i hi u
    apply down (fs.length - i) _ (by rw [List.length_ofFn]; omega)
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact (u j).property
  · rw [size]
    exact exceptional (down fs.length [] (by simp) (by simp))

end Q473Plus.Effect.FiniteProof

