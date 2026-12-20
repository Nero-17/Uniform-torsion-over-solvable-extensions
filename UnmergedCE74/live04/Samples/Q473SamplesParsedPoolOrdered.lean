import Q473SamplesStageOrdered
import SearchCode

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry FiniteProof
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

open scoped Classical
theorem Stage.samples_parsed_pool_ordered (s : Stage a n) (h : s.Valid)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
        z (IsLocalRing.closedPoint K) ∉ s.V n)
    {α : Type} [DecidableEq α] [Encodable α]
    (verify : α → Instruction α → ℕ → Bool)
    (occ : α → ℕ → Prop)
    (safe : ∀ x u t, verify x u t = true → ∀ k, occ x k → sampleCheck occ k u)
    (tag : Option (Fin n) → α)
    (root : ∀ i k, (s.actualLabels h (some i)).family.occurs k → occ (tag i) k)
    (trees : ∀ i, ∃ d, Derives (readPlans (parseCode verify)) (tag i, d))
    (m : ℕ) (hm : a.family.occurs m)
    (large : (Finset.univ.sup (fun i : Fin n =>
      (FiniteProof.bound (readPlans (parseCode verify)) (tag (some i)) (trees (some i))).val)) < m) :
    ∃ (pool : Finset ℕ) (op : List ℕ → Prop), m = pool.card ∧
      (∀ xs : List ℕ, ∀ hi : xs.length < n, (∀ x ∈ xs, x ∈ pool) → op xs →
        (s.actualLabels h (some (some ⟨xs.length, hi⟩))).family.occurs
          (pool.filter (fun x => ¬ op (xs ++ [x]))).card) ∧
      (∀ i ≤ n, ∀ u : Fin i → ↥pool, ¬ op (List.ofFn (fun j => (u j).val))) ∧
      (∀ xs : List ℕ, xs.length < n → (∀ x ∈ xs, x ∈ pool) →
        pool.filter (fun x => ¬ op (xs ++ [x])) = pool) ∧
      (∀ i ≤ n, ∀ x ∈ pool, ¬ op (List.replicate i x)) ∧
      (s.actualLabels h (some none)).family.occurs m ∧
      m ≤ (FiniteProof.bound (readPlans (parseCode verify)) (tag none) (trees none)).val := by
  have child (i : Fin n) (k : ℕ)
      (hk : (s.actualLabels h (some (some i))).family.occurs k) :
      k ≤ Finset.univ.sup (fun j : Fin n =>
        (FiniteProof.bound (readPlans (parseCode verify)) (tag (some j)) (trees (some j))).val) := by
    exact (checkedPlans (parseCode verify) occ (parse_local verify occ safe) (tag (some i)) (trees (some i)) k
      (root (some i) k hk)).trans
        (Finset.le_sup (f := fun j : Fin n =>
          (FiniteProof.bound (readPlans (parseCode verify)) (tag (some j)) (trees (some j))).val) (Finset.mem_univ i))
  obtain ⟨pool, op, size, step, prefixes, exc⟩ :=
    s.samplesOrderedActual h avoid _ m child large hm
  have allLists (xs : List ℕ) (len : xs.length ≤ n) (mem : ∀ x ∈ xs, x ∈ pool) : ¬ op xs := by
    have hit := prefixes xs.length len (fun j => ⟨xs.get j, mem _ (List.get_mem xs j)⟩)
    change ¬ op (List.ofFn xs.get) at hit
    simpa only [List.ofFn_get] using hit
  refine ⟨pool, op, size, step, prefixes, ?_, ?_, exc,
    checkedPlans (parseCode verify) occ (parse_local verify occ safe) (tag none) (trees none) m (root none m exc)⟩
  · intro xs len mem
    apply Finset.filter_true_of_mem
    intro x hx
    apply allLists (xs ++ [x]) (by simpa using Nat.succ_le_of_lt len)
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact mem y hy
    · have eq : y = x := by simpa using hy
      exact eq.symm ▸ hx
  · intro i hi x hx
    apply allLists (List.replicate i x) (by simpa using hi)
    intro y hy
    have eq : y = x := (List.mem_replicate.mp hy).2
    exact eq.symm ▸ hx

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
