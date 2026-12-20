import TowerMarkedIndex
open Filter Topology
namespace Q473Plus.Cad

theorem tower_component_coefficient {C : Type} [Fintype C]
    (r : ℕ) (p : Polynomial ℝ) (I : ℝ) (e f : C → ℕ) (intersection : C → ℝ)
    (cycle : (r.factorial : ℝ) * p.coeff r = ∑ i, (e i : ℝ) * intersection i)
    (projection : ∀ i, intersection i = (f i : ℝ) * I) :
    ((r+1).factorial : ℝ) * p.coeff r =
      ((r+1 : ℕ) : ℝ) * I * ((∑ i, e i * f i : ℕ) : ℝ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, cycle, Nat.cast_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [projection i, Nat.cast_mul]
  ring

theorem tower_volume_from_components {G : Type} [Group G] {ι : Type} [Fintype ι]
    (T : ℕ → Subgroup G) (anti : Antitone T) (b : ℕ)
    (finiteIndex : ∀ j, 0 < (T j).index)
    (C : ℕ → ι → Type) [∀ j i, Fintype (C j i)]
    (ram residue : ∀ j i, C j i → ℕ) (baseDegree : ι → ℝ)
    (intersection : ∀ j i, C j i → ℝ) (volume : ℕ → ℝ)
    {c : ℝ} (hc : 0 < c)
    (small : ∀ v, Tendsto (fun j => ((∑ z, ram j v z * residue j v z : ℕ) : ℝ) /
      ((T j).comap (T b).subtype).index) atTop (𝓝 0))
    (a u e : ℕ → ℕ → ℝ)
    (upper : ∀ j t, volume j < t → ∀ᶠ k in atTop, a j k ≤ t)
    (comparison : ∀ᶠ j in atTop, ∀ᶠ k in atTop, u j k ≤ a j k + e j k)
    (growth : ∀ᶠ j in atTop, ∀ t : ℝ, t < (((T j).comap (T b).subtype).index : ℝ) * c →
      ∀ N : ℕ, ∃ k ≥ N, t < u j k)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (p : ℕ → ι → Polynomial ℝ) (r : ℕ)
    (deg : ∀ᶠ j in atTop, ∀ i, (p j i).natDegree ≤ r)
    (cost : ∀ᶠ j in atTop, ∀ᶠ k in atTop,
      e j k ≤ ∑ i, ((r+1).factorial : ℝ) * ((p j i).eval (m k : ℝ) / (m k : ℝ)^r))
    (cycle : ∀ᶠ j in atTop, ∀ i, (r.factorial : ℝ) * (p j i).coeff r =
      ∑ z, (ram j i z : ℝ) * intersection j i z)
    (projection : ∀ᶠ j in atTop, ∀ i z,
      intersection j i z = (residue j i z : ℝ) * baseDegree i) :
    0 < c / (2 * ((T b).index : ℝ)) ∧
      ∀ᶠ j in atTop, c / (2 * ((T b).index : ℝ)) * (T j).index ≤ volume j := by
  refine tower_volume_from_marked_sections T anti b finiteIndex
    (fun j i => ∑ z, ram j i z * residue j i z)
    (fun i => ((r+1 : ℕ) : ℝ) * baseDegree i)
    volume hc small a u e upper comparison growth hm p r ((r+1).factorial : ℝ) deg cost ?_
  filter_upwards [cycle, projection] with j hj hp
  intro i
  exact (tower_component_coefficient r (p j i) (baseDegree i) (ram j i)
    (residue j i) (intersection j i) (hj i) (hp i)).le
end Q473Plus.Cad
