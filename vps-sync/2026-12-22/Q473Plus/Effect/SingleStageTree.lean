import Q473Plus.Effect.LocalTree
import Q473Plus.Effect.RealizedBranch
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData ChildTags
variable {K : Type} [Field K] {a : Ranked K}

theorem Tree.base_zero {s : Stage a 1} (h : s.Valid)
    (onto : ∀ b, ∃ x ∈ s.V 1, a.family.powers.p 0 x = b) :
    Tree (s.realizedBranch h none).val 0 := by
  have full : s.V 0 = Set.univ := by
    rw [h.proj 0 (by decide)]
    exact Set.eq_univ_of_forall onto
  let := h.irrBase
  let Z := a.residualBase s.V (h.op 0 (by decide)).1
  refine Tree.node _ (.finite 0) ?_ (fun _ => none) 0 rfl ?_
  · rintro k ⟨b,hb,_⟩
    let x : (vanishingIdeal Z).subscheme := b (IsLocalRing.closedPoint K)
    have mem := Set.mem_range_self (f := (vanishingIdeal Z).subschemeι) x
    rw [range_subschemeι,coe_support_vanishingIdeal] at mem
    change inv (a.family.powers.q 0) _ ∉ s.V 0 at mem
    rw [full] at mem
    exact (mem (Set.mem_univ _)).elim
  · intro c hc
    simp [Machine.support] at hc

theorem Tree.of_closed_child (b : Smaller rank a)
    (transfer : ∀ k, a.family.occurs k → b.val.family.occurs k)
    {n : ℕ} (t : Tree b.val n) : Tree a n := by
  let c : Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩ :=
    ⟨⟨b.val,trivial⟩,b.property⟩
  refine Tree.node _ (.recurse c) (fun k hk => .recurse (.inr (transfer k hk)))
    (fun _ => some n) n rfl ?_
  intro d hd m hm
  have eq : d = c := by simpa [Machine.support] using hd
  subst d
  obtain rfl := Option.some.inj hm
  exact t
theorem Tree.single_stage {s : Stage a 1} (h : s.Valid)
    (onto : ∀ b, ∃ x ∈ s.V 1, a.family.powers.p 0 x = b)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W 1,
      z ≫ a.family.powers.q 1 ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V 1)
    {n : ℕ} (t : Tree (s.realizedBranch h (some 0)).val n) : Tree a n := by
  apply Tree.of_closed_child (s.realizedBranch h (some 0)) _ t
  rintro k ⟨b,hb,⟨emb⟩⟩
  apply actualSmaller_occurs
  have full : s.V 0 = Set.univ := by
    rw [h.proj 0 (by decide)]
    exact Set.eq_univ_of_forall onto
  have result := a.family.powers.bad_sample s.V emb hb [] (by simp)
    (by simp [full]) (Finset.range k) (fun _ hx => Finset.mem_range.mp hx)
    (by
      rintro x _ ⟨hx,hit⟩
      apply avoid (a.family.powers.tuple emb [x] hx).val _ hit
      rw [← Category.assoc]
      exact (congrArg (fun y => y ≫ a.family.t) (a.family.powers.tuple emb [x] hx).property).trans hb.1)
  rw [Finset.card_range] at result
  exact result
#print axioms Tree.single_stage
#print axioms Tree.base_zero
#print axioms Tree.of_closed_child
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
