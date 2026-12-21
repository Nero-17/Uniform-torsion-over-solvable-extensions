import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked

theorem disjointSlicesNative93 {A X ι : Type*} [Fintype ι]
    (f : A → X) (V : ι → Set X)
    (disj : ∀ i j, i ≠ j → Disjoint (V i) (V j))
    (finite : ∀ i, Finite {a : A // f a ∈ V i}) :
    Finite {a : A // f a ∈ ⋃ i, V i} ∧
      Nat.card {a : A // f a ∈ ⋃ i, V i} = ∑ i, Nat.card {a : A // f a ∈ V i} := by
  classical
  letI : ∀ i, Fintype {a : A // f a ∈ V i} := fun i => @Fintype.ofFinite _ (finite i)
  let forget : (Σ i, {a : A // f a ∈ V i}) → {a : A // f a ∈ ⋃ i, V i} :=
    fun t => ⟨t.2.val,Set.mem_iUnion.mpr ⟨t.1,t.2.property⟩⟩
  have bij : Function.Bijective forget := by
    constructor
    · rintro ⟨i,a,ha⟩ ⟨j,b,hb⟩ h
      have he : a = b := congrArg Subtype.val h
      subst b
      have hij : i = j := Classical.byContradiction fun ne =>
        Set.disjoint_left.mp (disj i j ne) ha hb
      subst j
      rfl
    · rintro ⟨a,ha⟩
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
      exact ⟨⟨i,a,hi⟩,rfl⟩
  let e := Equiv.ofBijective forget bij
  refine ⟨Finite.of_injective e.symm e.symm.injective,?_⟩
  rw [← Nat.card_congr e]
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]

#print axioms disjointSlicesNative93
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
