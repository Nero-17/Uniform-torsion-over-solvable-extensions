import Q473Plus.Effect.PortalCode
namespace Q473Plus.Effect
open Atlas
variable {K S J : Type} [Field K] [Field S] [Algebra K S] [NumberField K] [Finite J]
    (A : J → Subalgebra K S) (h t : J → Sˣ) {l b : ℕ}
    (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))

def onePatch [DecidableEq S] [Encodable K]
    (hh : ∀ k, H k ∈ tupleSpace A h t (1,0))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (ht : ∀ k, T k ∈ tupleSpace A h t (b,-1)) (units : ∀ j, IsUnit ((T j).2 j))
    (c : ℕ) (q : Fin l) (hn : (H q).1 ≠ 0)
    (B : Subalgebra K S) (coord : B = Algebra.adjoin K (Set.range fun i => (H i).1 / (H q).1))
    (u : B) (nu : (u : S) ≠ 0) (i : J) (sub : A i ≤ openRing B u)
    (w : A i) (nw : w ≠ 0) (P : ℝ → Prop)
    (valid : ∀ v : A i →ₐ[K] K, v w ≠ 0 → P (pairHeight A H T b c i v)) :
    {p : Formula K (Fin l) //
      chartExpression (fun k => (H k).1 / (H q).1) p ≠ 0 ∧
      ∀ j, ∀ v : A j →ₐ[K] K, v ((H q).2 j) ≠ 0 →
      chartExpression (fun k => v ((H k).2 j) / v ((H q).2 j)) p ≠ 0 →
      P (pairHeight A H T b c j v)} := by
  let x := fun k => (H k).1 / (H q).1
  obtain ⟨m,p,ep,mem⟩ := portalCode x B coord u nu w.val (sub w.property)
  refine ⟨p,ep.symm ▸ mul_ne_zero (show w.val ≠ 0 from fun bad => nw (Subtype.ext bad))
    (pow_ne_zero _ nu),?_⟩
  intro j v hv hp
  obtain ⟨R,g,hj,eq,rep⟩ := ratio_point A h t H hh q hn j v hv
  obtain ⟨R',g',le,eg,k,n⟩ := extend_ratio x _ B coord u _ p ep R g rep hp m w.val rfl mem
    (sub w.property)
  have same : g'.comp (Subalgebra.inclusion (hj.trans le)) = v := by
    rw [← eq,← eg]
    rfl
  rw [← same,pair_change A h t H T hh pivot ht units c j i R' (hj.trans le) (sub.trans k) g']
  exact valid _ n
end Q473Plus.Effect
