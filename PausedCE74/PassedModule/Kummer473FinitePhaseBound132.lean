import Kummer473CyclicPhaseReturn132
import Kummer473FinitePowerBound118
namespace Q473.Kummer473
open AlgebraicGeometry Finset
open scoped Classical

theorem finitePhaseBound132 {K : Type} [Field K] {C B : Scheme.{0}}
    [∀ x : C, Algebra K (C.residueField x)] (f : C ⟶ B) (y : B)
    (fiber : Set.Finite {x : C | f x = y}) (e : C → ℕ) (s : ℕ)
    {S : Type} [Fintype S] (loop : Equiv.Perm S)
    (positive : ∀ x, f x = y → 0 < e x)
    (mark : Set C) (marked : ∀ x, x ∈ mark ↔ e x < s ∧ IsClosed ({x} : Set C) ∧
      FiniteDimensional K (C.residueField x))
    (base : ∀ x : C, Fin (Module.finrank K (C.residueField x)) → S)
    (label : S → Option (Σ x : C, Fin (Module.finrank K (C.residueField x))))
    (invariant : ∀ z, label (loop z) = label z)
    (initial : ∀ x ∈ (fiber.toFinset.filter fun x => x ∈ mark), ∀ j,
      label (base x j) = some ⟨x,j⟩)
    (phase : ∀ x : C, Fin (Module.finrank K (C.residueField x)) → S → ZMod (e x))
    (step : ∀ x ∈ (fiber.toFinset.filter fun x => x ∈ mark), ∀ j (n : ℕ),
      phase x j (loop ((loop ^ n) (base x j))) = phase x j ((loop ^ n) (base x j)) + 1)
    (inj : ∀ x ∈ (fiber.toFinset.filter fun x => x ∈ mark), ∀ j,
      Set.InjOn (phase x j) (Set.range fun n : ℕ => (loop ^ n) (base x j)))
    {G : Type} [Group G] (variation : G) (ord : orderOf variation = s)
    (bound : ℕ → ℕ) (hb : ∀ m : ℕ, variation ^ m ≠ 1 →
      (univ.filter fun z : S => (loop ^ m) z = z).card ≤ bound m) :
    (∑ x ∈ fiber.toFinset.filter (fun x => x ∈ mark),
      e x * Module.finrank K (C.residueField x)) ≤
        ∑ m ∈ Finset.Ico 1 s, bound m := by
  refine finitePowerBound118 (K := K) f y fiber e s loop positive mark marked base
    label invariant initial ?_ variation ord bound hb
  intro x hx j m
  exact cyclicPhaseReturn132 loop (base x j) (e x) (phase x j)
    (step x hx j) (inj x hx j) m

end Q473.Kummer473
