import Q473.Division.KernelComponent
import Q473.CountBridge.Dimension

namespace Q473Plus.Lie.Grid.Model
open TopologicalSpace Topology Q473.CountBridge

variable {G A X : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]
    [TopologicalSpace X] [NoetherianSpace X]

theorem fixed_labels_native44 (g : G) (p : A → X) (K : Set X)
    (hp : ∀ x, p x ∈ K ↔ g • x = x)
    (t : A → X → X) (ht : ∀ a, Continuous (t a))
    (act : ∀ a b, t a (p b) = p (b + a))
    (pres : ∀ a, g • a = a → Set.MapsTo (t a) K K)
    (B : AddSubgroup A)
    (inside : ∀ x, p x ∈ connectedComponentIn K (p 0) → x ∈ B) :
    ∃ m : ℕ, ∃ c : {x : A // g • x = x} → Fin m,
      ∀ x y, c x = c y → x.val - y.val ∈ B := by
  classical
  letI : NoetherianSpace K := NoetherianSpace.set K
  letI : Finite (irreducibleComponents K) := NoetherianSpace.finite_irreducibleComponents
  letI := Fintype.ofFinite (irreducibleComponents K)
  let q : {x : A // g • x = x} → K := fun x => ⟨p x.val, (hp _).mpr x.property⟩
  let c : {x : A // g • x = x} → irreducibleComponents K := fun x =>
    ⟨irreducibleComponent (q x), irreducibleComponent_mem_irreducibleComponents (q x)⟩
  let e := Fintype.equivFin (irreducibleComponents K)
  refine ⟨_, fun x => e (c x), ?_⟩
  intro x y he
  have ec : irreducibleComponent (q x) = irreducibleComponent (q y) :=
    congrArg Subtype.val (e.injective he)
  have hc : IsPreconnected (Subtype.val '' irreducibleComponent (q y) : Set X) :=
    isIrreducible_irreducibleComponent.isConnected.isPreconnected.image _
      continuous_subtype_val.continuousOn
  have same : p x.val ∈ connectedComponentIn K (p y.val) := by
    refine hc.subset_connectedComponentIn ⟨q y, mem_irreducibleComponent, rfl⟩ ?_
      ⟨q x, ?_, rfl⟩
    · rintro _ ⟨z, _, rfl⟩
      exact z.property
    · rw [← ec]
      exact mem_irreducibleComponent
  have neg : g • (-y.val) = -y.val := by rw [smul_neg, y.property]
  have moved := connectedComponentIn_mono _ (pres _ neg).image_subset
    ((ht (-y.val)).continuousOn.mapsTo_connectedComponentIn ((hp _).mpr y.property) same)
  rw [act, act, add_neg_cancel] at moved
  apply inside
  rw [sub_eq_add_neg]
  exact moved

theorem fixed_dimension_drop_native44 [IrreducibleSpace X]
    {a r : ℕ} (g : G) (p : A → X) (K : Set X)
    (hp : ∀ x, p x ∈ K ↔ g • x = x)
    (moved : ∃ x : A, g • x ≠ x) (closed : IsClosed K)
    (dx : topologicalKrullDim X = a)
    (db : topologicalKrullDim ↥(connectedComponentIn K (p 0)) = r) :
    r < a := by
  have proper : K ≠ Set.univ := by
    intro he
    obtain ⟨x,hx⟩ := moved
    exact hx ((hp x).mp (by rw [he]; exact Set.mem_univ _))
  have h := dim_lt_of_inducing (f := fun z : ↥(connectedComponentIn K (p 0)) => (z : X))
    IsInducing.subtypeVal closed proper (by
      rintro _ ⟨z,rfl⟩
      exact connectedComponentIn_subset _ _ z.property) dx
  rw [db, dx, Nat.cast_lt] at h
  exact h

end Q473Plus.Lie.Grid.Model

