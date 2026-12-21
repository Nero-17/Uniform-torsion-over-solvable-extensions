import Kummer473InfiniteCycleFixedSum118
namespace Q473.Kummer473
open AlgebraicGeometry Finset
open scoped Classical

theorem infinitePowerBound118 {K : Type} [Field K] {C B : Scheme.{0}}
    [∀ x : C, Algebra K (C.residueField x)] (f : C ⟶ B) (y : B)
    (fiber : Set.Finite {x : C | f x = y}) (e : C → ℕ) (ε v : ℝ) (hε : 0 < ε) (hv : 0 < v)
    {S : Type} [Fintype S] (loop : Equiv.Perm S)
    (positive : ∀ x, f x = y → 0 < e x)
    (mark : Set C) (marked : ∀ x, x ∈ mark ↔ ε * (e x : ℝ) * v < 1 ∧ IsClosed ({x} : Set C) ∧
      FiniteDimensional K (C.residueField x))
    (base : ∀ x : C, Fin (Module.finrank K (C.residueField x)) → S)
    (label : S → Option (Σ x : C, Fin (Module.finrank K (C.residueField x))))
    (invariant : ∀ z, label (loop z) = label z)
    (initial : ∀ x ∈ (fiber.toFinset.filter fun x => x ∈ mark), ∀ j,
      label (base x j) = some ⟨x,j⟩)
    (returns : ∀ x ∈ (fiber.toFinset.filter fun x => x ∈ mark), ∀ j (m : ℕ),
      (loop ^ m) (base x j) = base x j ↔ e x ∣ m)
    {G : Type} [Group G] (variation : G) (ord : orderOf variation = 0)
    (bound : ℕ → ℕ) (hb : ∀ m : ℕ, variation ^ m ≠ 1 →
      (univ.filter fun z : S => (loop ^ m) z = z).card ≤ bound m) :
    (∑ x ∈ fiber.toFinset.filter (fun x => x ∈ mark),
      e x * Module.finrank K (C.residueField x)) ≤
        ∑ m ∈ Finset.Ico 1 ⌈1 / (ε*v)⌉₊, bound m := by
  have h := infiniteCycleFixedSum118 (K := K) f y fiber e ε v hε hv loop positive
    mark marked base label invariant initial returns
  refine h.trans (Finset.sum_le_sum ?_)
  intro m hm
  obtain ⟨hm₁,hm₂⟩ := Finset.mem_Ico.mp hm
  apply hb
  intro he
  have hd := orderOf_dvd_of_pow_eq_one he
  rw [ord] at hd
  exact (Nat.ne_of_gt hm₁) (zero_dvd_iff.mp hd)

end Q473.Kummer473
