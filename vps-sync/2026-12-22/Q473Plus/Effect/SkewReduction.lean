import Q473Plus.Effect.DivisionPair
namespace Q473Plus.Effect.RankTables
variable {V G H : Type} [AddCommGroup V] [AddCommGroup G] [AddCommGroup H]
    (D : AddSubgroup (V × G)) (e : H ≃+ G × G)

def pairReduction : AddSubgroup ((V × V) × H) where
  carrier := {x | (x.1.1,(e x.2).1) ∈ D ∧ (x.1.2,(e x.2).2) ∈ D}
  zero_mem' := by simp; exact D.zero_mem
  add_mem' := by
    rintro x y ⟨hx,hy⟩ ⟨ha,hb⟩
    simp only [Set.mem_ofPred_eq,Prod.fst_add,Prod.snd_add,map_add]
    exact ⟨D.add_mem hx ha,D.add_mem hy hb⟩
  neg_mem' := by
    rintro x ⟨hx,hy⟩
    simp only [Set.mem_ofPred_eq,Prod.fst_neg,Prod.snd_neg,map_neg]
    exact ⟨D.neg_mem hx,D.neg_mem hy⟩

theorem pairReduction_onto (onto : ∀ x : G, ∃ v, (v,x) ∈ D) (x : H) :
    ∃ v, (v,x) ∈ pairReduction D e := by
  obtain ⟨v,hv⟩ := onto (e x).1
  obtain ⟨w,hw⟩ := onto (e x).2
  exact ⟨(v,w),hv,hw⟩

theorem pairReduction_single (single : ∀ v x y, (v,x) ∈ D → (v,y) ∈ D → x = y)
    (v : V × V) (x y : H) (hx : (v,x) ∈ pairReduction D e) (hy : (v,y) ∈ pairReduction D e) :
    x = y := by
  apply e.injective
  exact Prod.ext (single _ _ _ hx.1 hy.1) (single _ _ _ hx.2 hy.2)

theorem pairReduction_skew {R : Type} [Ring R] [StarRing R] [Module R V]
    (L : Subring R) (hs : ∀ z ∈ L, star z ∈ L)
    (T : L → G →+ G) (Z : L → H →+ H)
    (act : ∀ z : L, ∀ v x, (v,x) ∈ D → (z.val • v,T z x) ∈ D)
    (eq : ∀ z : L, ∀ x, e (Z z x) = (T z (e x).2,-T ⟨star z.val,hs _ z.property⟩ (e x).1))
    (z : L) (v : V × V) (x : H) (h : (v,x) ∈ pairReduction D e) :
    ((z.val • v.2, -(star z.val • v.1)),Z z x) ∈ pairReduction D e := by
  change (z.val • v.2,(e (Z z x)).1) ∈ D ∧ (-(star z.val • v.1),(e (Z z x)).2) ∈ D
  rw [eq]
  exact ⟨act z _ _ h.2,D.neg_mem (act ⟨star z.val,hs _ z.property⟩ _ _ h.1)⟩
end Q473Plus.Effect.RankTables
