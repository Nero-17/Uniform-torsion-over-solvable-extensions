import SearchElim
import SearchBasic

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas
variable {K I Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem atomic_exception (p : Formula K (Option I)) :
    ∃ d : ℕ, ∀ z : I → Ω, ∃ T : Finset Ω, T.card ≤ d ∧
      ∀ x y : Ω, x ∉ T → y ∉ T →
        ((Test.zero p).holds id (fun i => Option.elim i x z) ↔
         (Test.zero p).holds id (fun i => Option.elim i y z)) := by
  classical
  refine ⟨(expand 0 1 p).length,fun z => ?_⟩
  let a := coeffPoly id z (expand 0 1 p)
  refine ⟨a.roots.toFinset, (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' a).trans (coeffPoly_natDegree id z _)),?_⟩
  intro x y hx hy
  simp only [Test.holds, ← expand_spec (0 : K) 1 id rfl rfl]
  change a.IsRoot x ↔ a.IsRoot y
  by_cases h : a = 0
  · simp [h,Polynomial.IsRoot]
  · exact ⟨fun r => (hx (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h).mpr r))).elim,
      fun r => (hy (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h).mpr r))).elim⟩

theorem test_exception (p : Test K (Option I)) :
    ∃ d : ℕ, ∀ z : I → Ω, ∃ T : Finset Ω, T.card ≤ d ∧
      ∀ x y : Ω, x ∉ T → y ∉ T →
        (p.holds id (fun i => Option.elim i x z) ↔
         p.holds id (fun i => Option.elim i y z)) := by
  classical
  induction p with
  | zero p => exact atomic_exception p
  | neg a ha =>
    obtain ⟨d, hd⟩ := ha
    refine ⟨d, fun z => ?_⟩
    obtain ⟨T, hT, h⟩ := hd z
    refine ⟨T, hT, fun x y hx hy => ?_⟩
    simpa only [Test.holds] using not_congr (h x y hx hy)
  | conj a b ha hb =>
    obtain ⟨d, hd⟩ := ha
    obtain ⟨e, he⟩ := hb
    refine ⟨d + e, fun z => ?_⟩
    obtain ⟨T, hT, h⟩ := hd z
    obtain ⟨U, hU, g⟩ := he z
    refine ⟨T ∪ U, (Finset.card_union_le T U).trans (Nat.add_le_add hT hU), ?_⟩
    intro x y hx hy
    simp only [Finset.mem_union, not_or] at hx hy
    simpa only [Test.holds] using and_congr (h x y hx.1 hy.1) (g x y hx.2 hy.2)
  | disj a b ha hb =>
    obtain ⟨d, hd⟩ := ha
    obtain ⟨e, he⟩ := hb
    refine ⟨d + e, fun z => ?_⟩
    obtain ⟨T, hT, h⟩ := hd z
    obtain ⟨U, hU, g⟩ := he z
    refine ⟨T ∪ U, (Finset.card_union_le T U).trans (Nat.add_le_add hT hU), ?_⟩
    intro x y hx hy
    simp only [Finset.mem_union, not_or] at hx hy
    simpa only [Test.holds] using or_congr (h x y hx.1 hy.1) (g x y hx.2 hy.2)

theorem query_exception [IsAlgClosed Ω] (q : Query K (Option I)) :
    ∃ d : ℕ, ∀ z : I → Ω, ∃ T : Finset Ω, T.card ≤ d ∧
      ∀ x y : Ω, x ∉ T → y ∉ T →
        (Query.holds id q (fun i => Option.elim i x z) ↔
         Query.holds id q (fun i => Option.elim i y z)) := by
  obtain ⟨d, hd⟩ := test_exception (Ω := Ω)
    (eliminate (1 : K) (eliminateBasic 0 1) q)
  refine ⟨d, fun z => ?_⟩
  obtain ⟨T, hcard, hT⟩ := hd z
  refine ⟨T, hcard, ?_⟩
  intro x y hx hy
  have h := fun (w : Option I → Ω) =>
    eliminate_spec (1 : K) (eliminateBasic 0 1) id rfl
      (fun {J} b u => eliminateBasic_spec 0 1 id rfl rfl b u) q w
  exact (h (fun i => Option.elim i x z)).symm.trans
    ((hT x y hx hy).trans (h (fun i => Option.elim i y z)))

#print axioms query_exception
end Q473Plus.Effect.FiniteProof.Leaf19
