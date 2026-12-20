import Legendre473AddDomainCover

namespace Q473.Legendre473
open Q473.Variety.Legendre473

variable {R K : Type*} [CommRing R] [Algebra ℚ R] [Field K]

private def liftRoot (k : RootOrder ℚ) : RootOrder R where
  r := algebraMap ℚ R k.r
  s := algebraMap ℚ R k.s
  t := algebraMap ℚ R k.t
  sum := by rw [← map_add, ← map_add, k.sum, map_ofNat]
  pair := by rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, k.pair, map_ofNat]
  prod := by simpa using congrArg (algebraMap ℚ R) k.prod
  unit := by simpa using k.unit.map (algebraMap ℚ R)

private theorem avoid_map [CharZero K] (f : R →+* K) (p : WeightedPoint R)
    (hp : IsCoprime p.a p.b) (z : K) :
    ∃ k : RootOrder R, f (p.translate k).b ≠ 0 ∧
      f (p.translate k).a / f (p.translate k).b ≠ z := by
  have hab : f p.a ≠ 0 ∨ f p.b ≠ 0 := by
    obtain ⟨u,v,h⟩ := hp
    by_contra! hz
    simpa [hz.1,hz.2] using congrArg f h
  rcases shift_separate (f p.a) (f p.b) z hab with h | h | h
  · refine ⟨liftRoot ⟨0,1,3,by norm_num,by norm_num,by norm_num,by norm_num [isUnit_iff_ne_zero]⟩, ?_⟩
    simpa [liftRoot, WeightedPoint.translate, shiftXNum, shiftDen, map_ofNat] using h
  · refine ⟨liftRoot ⟨1,0,3,by norm_num,by norm_num,by norm_num,by norm_num [isUnit_iff_ne_zero]⟩, ?_⟩
    simpa [liftRoot, WeightedPoint.translate, shiftXNum, shiftDen, map_ofNat] using h
  · refine ⟨liftRoot ⟨3,0,1,by norm_num,by norm_num,by norm_num,by norm_num [isUnit_iff_ne_zero]⟩, ?_⟩
    simpa [liftRoot, WeightedPoint.translate, shiftXNum, shiftDen, map_ofNat] using h

def secantBasicElement (p q : WeightedPoint R) : R :=
  p.b * q.b * (q.a * p.b - p.a * q.b)

theorem secant_basic_cover (p q : WeightedPoint R)
    (hp : IsCoprime p.a p.b) (hq : IsCoprime q.a q.b) :
    (⨆ k : RootOrder R, ⨆ l : RootOrder R, PrimeSpectrum.basicOpen
      (secantBasicElement (p.translate k) (q.translate l))) = ⊤ := by
  classical
  apply top_unique
  intro x _
  letI : x.asIdeal.IsPrime := x.isPrime
  let F := FractionRing (R ⧸ x.asIdeal)
  let f : R →+* F := (algebraMap (R ⧸ x.asIdeal) F).comp (Ideal.Quotient.mk x.asIdeal)
  let g := f.comp (algebraMap ℚ R)
  letI : CharZero F := ⟨fun m n h => by
    apply (Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℚ))
    apply g.injective
    rw [map_natCast, map_natCast]; exact h⟩
  obtain ⟨k,hk,_⟩ := avoid_map f p hp 0
  obtain ⟨l,hl,hd⟩ := avoid_map f q hq (f (p.translate k).a / f (p.translate k).b)
  have hn : f (secantBasicElement (p.translate k) (q.translate l)) ≠ 0 := by
    simp only [secantBasicElement,map_mul,map_sub]
    exact mul_ne_zero (mul_ne_zero hk hl)
      (sub_ne_zero.mpr (fun h => hd ((div_eq_div_iff hl hk).mpr h)))
  refine (le_iSup_of_le k (le_iSup_of_le l le_rfl) :
    PrimeSpectrum.basicOpen (secantBasicElement (p.translate k) (q.translate l)) ≤
      ⨆ i : RootOrder R, ⨆ j : RootOrder R, PrimeSpectrum.basicOpen
        (secantBasicElement (p.translate i) (q.translate j))) ?_
  rw [PrimeSpectrum.mem_basicOpen]
  intro h
  apply hn
  exact (congrArg (algebraMap (R ⧸ x.asIdeal) F)
    (Ideal.Quotient.eq_zero_iff_mem.mpr h)).trans (map_zero _)

end Q473.Legendre473


