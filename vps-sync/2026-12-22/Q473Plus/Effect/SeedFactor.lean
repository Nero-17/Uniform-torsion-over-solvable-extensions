import Q473Plus.Effect.SeedBound
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Polynomial
set_option maxHeartbeats 2200000
def seedDegree (p : ℤ[X]) : ℕ := p.coeff.support.sup id
def seedBound (p : ℤ[X]) : ℕ :=
  2 ^ seedDegree p * ∑ i ∈ p.coeff.support, (p.coeff i).natAbs
theorem seedDegree_eq (p : ℤ[X]) : seedDegree p = p.natDegree := by
  apply le_antisymm
  · exact Finset.sup_le fun i hi => le_natDegree_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    by_contra hn
    exact hi.not_ge (Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hn))
abbrev SeedVector (n B : ℕ) := Fin (n+1) → Fin (2*B+1)
variable {n B : ℕ}
def seedValue (v : SeedVector n B) (i : ℕ) : ℤ :=
  if h : i < n+1 then (v ⟨i,h⟩).val - (B : ℤ) else 0
def seedVectorPoly (v : SeedVector n B) : ℤ[X] :=
  AddMonoidAlgebra.ofCoeff ⟨(Finset.range (n+1)).filter (fun i => seedValue v i ≠ 0),
    seedValue v, by
      intro i
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right,fun h => ⟨by by_contra hn; simp [seedValue,hn] at h,h⟩⟩⟩
theorem seedVector_degree (v : SeedVector n B) : (seedVectorPoly v).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  change seedValue v i = 0
  simp [seedValue,show ¬ i < n+1 by omega]
theorem seedVector_hit (p q : ℤ[X]) (hp : p.Monic) (hq : q.Monic) (dv : q ∣ p) :
    ∃ v : SeedVector (seedDegree p) (seedBound p), seedVectorPoly v = q := by
  have hb (i : ℕ) : (q.coeff i).natAbs ≤ seedBound p := by
    unfold seedBound
    rw [seedDegree_eq]
    exact seedCoeffBound p q hp hq dv i
  let v : SeedVector (seedDegree p) (seedBound p) := fun i =>
    ⟨(q.coeff i + (seedBound p : ℤ)).toNat, by have := hb i; omega⟩
  refine ⟨v,?_⟩
  ext i
  change seedValue v i = q.coeff i
  unfold seedValue
  split
  · simp only [v]; have := hb i; omega
  · have := Polynomial.natDegree_le_of_dvd dv hp.ne_zero
    have := seedDegree_eq p
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

def seedComposite (p : ℤ[X]) : Bool :=
  let n := seedDegree p
  let B := seedBound p
  decide (∃ v w : SeedVector n B, 0 < seedDegree (seedVectorPoly v) ∧
    0 < seedDegree (seedVectorPoly w) ∧ ∀ i : Fin (2*n+1),
    p.coeff i = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i.val, seedValue v x.1 * seedValue w x.2)
#print axioms seedVector_hit
theorem seedComposite_spec (p : ℤ[X]) (hp : p.Monic) (h1 : p ≠ 1) :
    seedComposite p = false ↔ Irreducible (p.map (algebraMap ℤ ℚ)) := by
  rw [← hp.irreducible_iff_irreducible_map_fraction_map]
  unfold seedComposite
  simp only [decide_eq_false_iff_not]
  constructor
  · intro hn
    apply (hp.irreducible_iff_lt_natDegree_lt h1).mpr
    intro q hq hd dv
    obtain ⟨v,hv⟩ := seedVector_hit p q hp hq dv
    obtain ⟨r,hr⟩ := dv
    have mr := hq.of_mul_monic_left (hr ▸ hp : (q*r).Monic)
    obtain ⟨w,hw⟩ := seedVector_hit p r hp mr ⟨q,hr.trans (mul_comm _ _)⟩
    apply hn
    refine ⟨v,w,?_,?_,?_⟩
    · rw [seedDegree_eq,hv]
      exact (Finset.mem_Ioc.mp hd).1
    · rw [seedDegree_eq,hw]
      have dd := Finset.mem_Ioc.mp hd
      rw [hr,Polynomial.natDegree_mul hq.ne_zero mr.ne_zero] at dd
      omega
    · intro i
      change p.coeff i = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i.val,
        (seedVectorPoly v).coeff x.1 * (seedVectorPoly w).coeff x.2
      rw [← Polynomial.coeff_mul,hv,hw]
      exact congrArg (fun a : ℤ[X] => a.coeff i.val) hr
  · rintro hi ⟨v,w,hv,hw,h⟩
    rw [seedDegree_eq] at hv hw
    have eq : p = seedVectorPoly v * seedVectorPoly w := by
      ext i
      by_cases hs : i < 2 * seedDegree p + 1
      · rw [Polynomial.coeff_mul]
        exact h ⟨i,hs⟩
      · have d := seedDegree_eq p
        have dg : (seedVectorPoly v * seedVectorPoly w).natDegree ≤ seedDegree p + seedDegree p :=
          Polynomial.natDegree_mul_le.trans (Nat.add_le_add (seedVector_degree v) (seedVector_degree w))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact (hi.isUnit_or_isUnit eq).elim
      (Polynomial.not_isUnit_of_natDegree_pos _ hv) (Polynomial.not_isUnit_of_natDegree_pos _ hw)
#print axioms seedComposite_spec
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
