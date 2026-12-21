import FiniteFrame53

namespace Q473Plus.Cad

/-- The identity basis vector has trivial stabilizer for the right
translation convention used in finiteFrame53. -/
theorem regularUnitFrame53 (G L : Type*) [Group G] [Field L] [DecidableEq G] :
    ∀ g : G, (∀ i : G, (if i * g = 1 then (1 : L) else 0) =
      (if i = 1 then (1 : L) else 0)) → g = 1 := by
  intro g h
  by_contra hg
  have bad : (0 : L) = 1 := by simpa [hg] using h 1
  exact zero_ne_one bad

/-- Nonemptiness of the free locus on field-valued points. -/
theorem regularFreeLocus53_nonempty (G L : Type*) [Group G] [Field L] :
    Set.Nonempty {w : G → L | ∀ g : G, (∀ i, w (i * g) = w i) → g = 1} := by
  classical
  exact ⟨fun i => if i = 1 then 1 else 0, regularUnitFrame53 G L⟩

end Q473Plus.Cad
