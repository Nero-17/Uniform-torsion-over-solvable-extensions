import SearchProjection

namespace Q473Plus.Effect.FiniteProof
open CategoryTheory AlgebraicGeometry

theorem projection_exceptional_sample {K α : Type} [Field K]
    (family : α → Payload.GeometricFamily K) (a b : α) (fs : List α)
    (V : ∀ i, Set ↥((family a).powers.W i))
    (base : family b = (family a).powers.basePart V)
    (fibres : ∀ i < fs.length, family (fs[i]?.getD b) = (family a).powers.fibrePart V i)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ (family a).powers.W fs.length,
      z ≫ (family a).powers.q fs.length ≫ (family a).t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ V fs.length)
    (M m : ℕ) (bounds : ∀ i < fs.length, ∀ k,
      (family (fs[i]?.getD b)).occurs k → k ≤ M)
    (large : M < m) (hm : (family a).occurs m) : (family b).occurs m := by
  classical
  obtain ⟨s, op, size, exceptional, step, top⟩ :=
    projection_sample family a b fs V base fibres avoid m hm
  subst m
  have down : ∀ d : ℕ, ∀ xs : List ℕ, xs.length + d = fs.length →
      (∀ x ∈ xs, x ∈ s) → ¬ op xs := by
    intro d
    induction d with
    | zero => exact fun xs h => top xs (by simpa using h)
    | succ d ih =>
      intro xs len mem good
      have lt : xs.length < fs.length := by omega
      have small := bounds xs.length lt _ (step xs lt mem good)
      have full : s.filter (fun x => ¬ op (x :: xs)) = s := by
        apply Finset.filter_true_of_mem
        intro x hx
        apply ih (x :: xs) (by simp only [List.length_cons]; omega)
        intro y hy
        rcases List.mem_cons.mp hy with rfl | h
        · exact hx
        · exact mem y h
      rw [full] at small
      exact (Nat.not_le_of_lt large) small
  exact exceptional (down fs.length [] (by simp) (by simp))

end Q473Plus.Effect.FiniteProof
