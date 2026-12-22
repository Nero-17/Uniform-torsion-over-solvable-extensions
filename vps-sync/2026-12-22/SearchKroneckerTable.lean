import SearchKronecker
import Q473Plus.Effect.SeedFactor

namespace Q473Plus.Effect.FiniteProof
open Polynomial Payload.GeometricFamily.Ranked.ChildTags

def samplePoints (p : Polynomial ℤ) : Finset ℤ :=
  (Finset.Icc (0 : ℤ) (2 * (seedDegree p : ℤ))).filter (fun x => p.eval x ≠ 0)

theorem samplePoints_spec (p : Polynomial ℤ) (hp : p ≠ 0) :
    p.natDegree < (samplePoints p).card ∧ ∀ x ∈ samplePoints p, p.eval x ≠ 0 := by
  refine ⟨?_,fun _ hx => (Finset.mem_filter.mp hx).2⟩
  let s := Finset.Icc (0 : ℤ) (2 * (seedDegree p : ℤ))
  have sub : s ⊆ samplePoints p ∪ p.roots.toFinset := by
    intro x hx
    by_cases h : p.eval x = 0
    · exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩)
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have roots := (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
  have size : s.card = 2 * p.natDegree + 1 := by
    unfold s
    rw [Int.card_Icc,seedDegree_eq]
    omega
  omega

abbrev FactorRows (p : Polynomial ℤ) :=
  ∀ x : ↥(samplePoints p), ↥(signedFactors (p.eval x.val))

def factorTable (p : Polynomial ℤ) : Bool :=
  let n := seedDegree p
  let B := seedBound p
  decide (∃ t : FactorRows p, ∃ v w : SeedVector n B,
    0 < seedDegree (seedVectorPoly v) ∧ 0 < seedDegree (seedVectorPoly w) ∧
    (∀ x : ↥(samplePoints p), (seedVectorPoly v).eval x.val = (t x).val) ∧
    ∀ i : Fin (2*n+1), p.coeff i =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i.val, seedValue v x.1 * seedValue w x.2)

theorem factorTable_spec (p : Polynomial ℤ) (hp : p.Monic) (h1 : p ≠ 1) :
    factorTable p = false ↔ Irreducible (p.map (algebraMap ℤ ℚ)) := by
  unfold factorTable
  simp only [decide_eq_false_iff_not]
  constructor
  · intro no
    by_contra red
    obtain ⟨enough,nonroot⟩ := samplePoints_spec p hp.ne_zero
    obtain ⟨q,hq,dv,pos,_,lt,vals,_⟩ :=
      kronecker_factor p hp h1 red _ (by omega : p.natDegree / 2 < (samplePoints p).card) nonroot
    obtain ⟨v,hv⟩ := seedVector_hit p q hp hq dv
    obtain ⟨r,hr⟩ := dv
    have mr := hq.of_mul_monic_left (hr ▸ hp : (q*r).Monic)
    obtain ⟨w,hw⟩ := seedVector_hit p r hp mr ⟨q,hr.trans (mul_comm _ _)⟩
    refine no ⟨fun x => ⟨q.eval x.val,vals _ x.property⟩,v,w,?_,?_,?_,?_⟩
    · rw [seedDegree_eq,hv]
      exact pos
    · rw [seedDegree_eq,hw]
      rw [hr,natDegree_mul hq.ne_zero mr.ne_zero] at lt
      omega
    · intro x
      rw [hv]
    · intro i
      change p.coeff i = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i.val,
        (seedVectorPoly v).coeff x.1 * (seedVectorPoly w).coeff x.2
      rw [← Polynomial.coeff_mul,hv,hw]
      exact congrArg (fun a : Polynomial ℤ => a.coeff i.val) hr
  · rintro irr ⟨_,v,w,hv,hw,_,eq⟩
    have h := (seedComposite_spec p hp h1).mpr irr
    unfold seedComposite at h
    simp only [decide_eq_false_iff_not] at h
    exact h ⟨v,w,hv,hw,eq⟩

#print axioms samplePoints_spec
#print axioms factorTable_spec
end Q473Plus.Effect.FiniteProof
