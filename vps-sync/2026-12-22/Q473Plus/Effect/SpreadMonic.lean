import Mathlib
namespace Q473Plus.Effect.RelativeConstants
open Polynomial
variable {K : Type} [Field K]
theorem spread_monic (R : Type) [CommRing R] [IsDomain R] [Algebra R K] [IsFractionRing R K]
    (p : Polynomial K) (hp : p.Monic) :
    ∃ s : R, s ≠ 0 ∧ ∃ (j : Localization.Away s →+* K) (q : Polynomial (Localization.Away s)),
      Function.Injective j ∧ j.comp (algebraMap R _) = algebraMap R K ∧ q.map j = p ∧
      q.Monic ∧ q.natDegree = p.natDegree ∧ (p.Separable → q.Separable) := by
  classical
  have bez : ∃ a b : Polynomial K, p.Separable → a * p + b * derivative p = 1 := by
    by_cases h : p.Separable
    · obtain ⟨a,b,e⟩ := (separable_def p).mp h
      exact ⟨a,b,fun _ => e⟩
    exact ⟨0,0,fun h' => (h h').elim⟩
  obtain ⟨a,b,e⟩ := bez
  let polys : Finset (Polynomial K) := {p,a,b}
  let coeffs := polys.biUnion (fun f => f.support.image f.coeff)
  obtain ⟨⟨s,hs⟩,hc⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) coeffs id
  have hn : algebraMap R K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  let j : Localization.Away s →+* K := IsLocalization.Away.lift s (isUnit_iff_ne_zero.mpr hn)
  have hj (x : R) : j (algebraMap R _ x) = algebraMap R K x :=
    IsLocalization.Away.lift_eq s (isUnit_iff_ne_zero.mpr hn) x
  have inj : Function.Injective j := by
    apply (injective_iff_map_eq_zero j).mpr
    intro x hx
    obtain ⟨⟨b,t⟩,ht⟩ := IsLocalization.surj (Submonoid.powers s) x
    change x * algebraMap R _ t.val = algebraMap R _ b at ht
    have hb := congrArg j ht
    rw [map_mul, hx, zero_mul, hj] at hb
    have be : b = 0 := IsFractionRing.injective R K (hb.symm.trans (map_zero _).symm)
    rw [be, map_zero] at ht
    exact (IsLocalization.map_units (Localization.Away s) t).mul_left_inj.mp
      (ht.trans (zero_mul _).symm)
  have lift (f : Polynomial K) (hf : f ∈ polys) : ∃ q, Polynomial.map j q = f := by
    suffices h : f ∈ Polynomial.lifts j from h
    apply (lifts_iff_coeff_lifts f).mpr
    intro n
    by_cases h : f.coeff n = 0
    · exact ⟨0, (map_zero j).trans h.symm⟩
    obtain ⟨r,hr⟩ := hc (f.coeff n) (Finset.mem_biUnion.mpr
      ⟨f,hf,Finset.mem_image.mpr ⟨n,mem_support_iff.mpr h,rfl⟩⟩)
    change algebraMap R K r = s • f.coeff n at hr
    rw [Algebra.smul_def] at hr
    refine ⟨algebraMap R _ r * IsLocalization.Away.invSelf s, ?_⟩
    apply mul_left_cancel₀ hn
    rw [← hr, ← hj s, ← map_mul, mul_left_comm, IsLocalization.Away.mul_invSelf, mul_one, hj]
  obtain ⟨q,hq⟩ := lift p (by simp [polys])
  refine ⟨s,fun h => hn (by rw [h,map_zero]),j,q,inj,RingHom.ext hj,hq,
    monic_of_injective inj (hq.symm ▸ hp), ?_, ?_⟩
  · exact (natDegree_map_eq_of_injective inj q).symm.trans (congrArg natDegree hq)
  intro sep
  obtain ⟨u,hu⟩ := lift a (by simp [polys])
  obtain ⟨v,hv⟩ := lift b (by simp [polys])
  apply (separable_def q).mpr
  refine ⟨u,v, Polynomial.map_injective j inj ?_⟩
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,← derivative_map,hu,hv,hq,
    e sep,Polynomial.map_one]
#print axioms spread_monic
end Q473Plus.Effect.RelativeConstants
