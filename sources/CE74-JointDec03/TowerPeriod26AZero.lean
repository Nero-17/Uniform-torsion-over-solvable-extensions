import TowerPeriod25Fiber

namespace Q473Plus.Cad

/-- Recover a single proper hypersurface on an affine chart from the
indexed exceptional-set conclusion, using only countability of its ring. -/
theorem cad_single_equation {k R B : Type} [Field k] [CommRing R] [Nontrivial R]
    [Countable R] [Algebra k R] (base : B → R →ₐ[k] k) (P : B → Prop)
    (bound : ∀ Z : ℕ → Set B,
      (∀ r : R, r ≠ 0 → ∃ l, ∀ x, base x r = 0 → x ∈ Z l) →
      ∃ l, ∀ x, P x → x ∈ Z l) :
    ∃ r : R, r ≠ 0 ∧ ∀ x, P x → base x r = 0 := by
  letI : Nonempty {r : R // r ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {r : R // r ≠ 0}
  obtain ⟨l, hl⟩ := bound (fun i => {x | base x (e i).val = 0}) (by
    intro r hr
    obtain ⟨i, hi⟩ := he ⟨r, hr⟩
    refine ⟨i, fun x hx => ?_⟩
    change base x (e i).val = 0
    rw [hi]
    exact hx)
  exact ⟨(e l).val, (e l).property, hl⟩

end Q473Plus.Cad
