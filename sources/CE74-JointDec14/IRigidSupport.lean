import Mathlib

namespace Q473

/-- The index type may be the subtype of primes in a fixed finite support.
Only the realized local codes need to form finite sets. -/
theorem finiteIntegralTowerClasses
    {Prime Tower Class : Type*} [Finite Prime]
    {Code : Prime → Type*}
    (localCode : (p : Prime) → Tower → Code p)
    (localFinite : ∀ p, (Set.range (localCode p)).Finite)
    (towerClass : Tower → Class)
    (rigid : ∀ x y, (∀ p, localCode p x = localCode p y) →
      towerClass x = towerClass y) :
    (Set.range towerClass).Finite := by
  classical
  letI : ∀ p, Fintype (Set.range (localCode p)) :=
    fun p => (localFinite p).fintype
  letI := Fintype.ofFinite Prime
  let representative : Set.range towerClass → Tower :=
    fun c => Classical.choose c.property
  have represents (c : Set.range towerClass) :
      towerClass (representative c) = c.val :=
    Classical.choose_spec c.property
  let encode : Set.range towerClass → ((p : Prime) → Set.range (localCode p)) :=
    fun c p => ⟨localCode p (representative c), representative c, rfl⟩
  have injective : Function.Injective encode := by
    intro c d h
    apply Subtype.ext
    rw [← represents c, ← represents d]
    apply rigid
    intro p
    exact congrArg Subtype.val (congrFun h p)
  exact Finite.of_injective encode injective

end Q473
