import s03_772_actual_tower

namespace Q473Plus.Surface.Actual772
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open scoped Topology
open Reduce772

private theorem descend772 {X Y D : Type*} [Group X] [Group Y] [Group D]
    (q : X →* Y) (f : X →* D) (sur : Function.Surjective q) (hk : q.ker ≤ f.ker) :
    ∃! g : Y →* D, f = g.comp q := by
  choose s hs using sur
  have eqf (x y : X) (h : q x = q y) : f x = f y := by
    have hxy : x / y ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_div, div_eq_one]
      exact h
    have he := MonoidHom.mem_ker.mp (hk hxy)
    rwa [map_div, div_eq_one] at he
  let g : Y →* D := {
    toFun := fun y => f (s y)
    map_one' := (eqf (s 1) 1 (by rw [hs, map_one])).trans (map_one f)
    map_mul' := fun y z =>
      (eqf (s (y*z)) (s y * s z) (by rw [hs, map_mul, hs, hs])).trans (map_mul f _ _) }
  refine ⟨g, ?_, ?_⟩
  · ext x
    exact eqf x (s (q x)) (hs _).symm
  · intro h hh
    ext y
    change h y = f (s y)
    rw [hh, MonoidHom.comp_apply, hs]

variable {p : ℕ} [Fact p.Prime] (U : Subgroup (fourFactor p))
    (odd : Odd p) (op : IsOpen (U : Set (fourFactor p)))
    (pro : ∀ (G : Type) [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
      (q : U →* G), Continuous q → Function.Surjective q → IsPGroup p G)
    {D : Type*} [Group D] [TopologicalSpace D] [DiscreteTopology D]
    (f : U →* D) (hf : Continuous f)

include odd op pro hf in
theorem pi_factor :
    ∃ n, (π U n).ker ≤ f.ker ∧
      ∃! g : (red (A U) n).range →* D, f = g.comp (π U n) := by
  have ho : IsOpen (f.ker : Set U) :=
    (isOpen_discrete ({1} : Set D)).preimage hf
  obtain ⟨n, hn⟩ := (actual_tower U odd op pro).2.1 _ (ho.mem_nhds f.ker.one_mem)
  exact ⟨n, hn, descend772 (π U n) f (red (A U) n).rangeRestrict_surjective hn⟩

include odd op pro hf in
theorem pi_factor_two (hd : Nat.card D = 2) :
    ∃ n, ∃ g : (red (A U) n).range →* D, f = g.comp (π U n) ∧
      (∀ h : (red (A U) n).range →* D, f = h.comp (π U n) → h = g) ∧
      g = 1 ∧ f = 1 := by
  obtain ⟨n, _, g, hg, uniq⟩ := pi_factor U odd op pro f hf
  have ca := (actual_tower U odd op pro).1.continuous
  have rr := reduction (A U) (fun i j => ca.matrix_elem i j) n
  letI : Finite (red (A U) n).range := rr.1
  letI : TopologicalSpace (red (A U) n).range := ⊥
  letI : DiscreteTopology (red (A U) n).range := ⟨rfl⟩
  have hp := pro _ (π U n) rr.2.2.1 rr.2.1
  have trivialG : g = 1 := by
    ext x
    change g x = 1
    obtain ⟨k, hk⟩ := hp x
    have hpow : g x ^ (p ^ k) = 1 := by rw [← map_pow, hk, map_one]
    have htwo : g x ^ Nat.card D = 1 := pow_card_eq_one'
    rw [hd] at htwo
    obtain ⟨m, hm⟩ := (show Odd (p ^ k) from odd.pow)
    rw [hm, pow_succ, pow_mul, htwo, one_pow, one_mul] at hpow
    exact hpow
  refine ⟨n, g, hg, uniq, trivialG, ?_⟩
  rw [hg, trivialG]
  rfl

end Q473Plus.Surface.Actual772
#print axioms Q473Plus.Surface.Actual772.pi_factor
#print axioms Q473Plus.Surface.Actual772.pi_factor_two
