import Q473.CountBridge.Immersion
import Q473.CountBridge.Strata

/-! # Covering a family by locally closed subschemes

Membership of a point in the underlying image of a preimmersion suffices
to recover the lift of its morphism from the reduced scheme Spec k. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Q473.CountBridge

universe u
variable {k : Type u} [Field k]

structure ImmersedStrata (admissible : Problem k → Prop)
    (target : ∀ T Z : Scheme.{u}, (Z ⟶ T) → Prop) (P : Problem k)
    (r d : ℕ) (V : Set P.parameters) where
  N : ℕ
  pieces : Fin N → Branch admissible target r d
  j : ∀ i, (pieces i).X ⟶ P.X
  a : ∀ i, (pieces i).A ⟶ P.B
  sourceImm : ∀ i, IsPreimmersion (j i)
  baseImm : ∀ i, IsPreimmersion (a i)
  liftsOver : ∀ i, j i ≫ P.x = (pieces i).x ≫ (pieces i).π ≫ a i
  ground : ∀ i, (pieces i).π ≫ a i ≫ P.β = (pieces i).β
  baseCover : ∀ t ∈ V, ∀ i, t.val ∈ Set.range (a i)
  cover : ∀ t ∈ V, ∀ x ∈ P.locus, P.x x = t.val → ∃ i, x ∈ Set.range (j i)

variable {admissible : Problem k → Prop}
variable {target : ∀ T Z : Scheme.{u}, (Z ⟶ T) → Prop}
variable {P : Problem k} {r d : ℕ} {V : Set P.parameters}

def ImmersedStrata.toStratification (F : ImmersedStrata admissible target P r d V) :
    Stratification admissible target P r d V where
  N := F.N
  pieces := F.pieces
  j := F.j
  a := F.a
  mono := fun i => by
    have := F.baseImm i
    infer_instance
  liftsOver := F.liftsOver
  ground := F.ground
  baseCover := by
    intro b hb i
    have := F.baseImm i
    apply lift_of_range_subset
    rintro _ ⟨s,rfl⟩
    have heq : s = Classical.arbitrary (ptSpec k) :=
      (specOrderIsoPrimeSpectrum (CommRingCat.of k)).injective
        (Subsingleton.elim (α := PrimeSpectrum k) _ _)
    rw [heq]
    exact F.baseCover _ hb i
  cover := by
    intro b hb p
    let s := Classical.arbitrary (ptSpec k)
    have h : P.x (p.val.val s) = (P.place b).val :=
      congrArg (fun f : ptSpec k ⟶ P.B => f s) p.val.property
    obtain ⟨i,hi⟩ := F.cover _ hb _ (p.property ⟨s,rfl⟩) h
    have := F.sourceImm i
    refine ⟨i, lift_of_range_subset _ _ ?_⟩
    rintro _ ⟨t,rfl⟩
    have heq : t = s := (specOrderIsoPrimeSpectrum (CommRingCat.of k)).injective
      (Subsingleton.elim (α := PrimeSpectrum k) _ _)
    rw [heq]
    exact hi

def HasImmersedStrata (admissible : Problem k → Prop)
    (target : ∀ T Z : Scheme.{u}, (Z ⟶ T) → Prop) : Prop :=
  ∀ P : Problem k, admissible P → NoetherianSpace P.parameters ∧
    ∀ r d, P.rankBelow r d →
    ∀ Z : Set P.parameters, IsClosed Z → IsIrreducible Z →
    ∃ U : Set P.parameters, IsOpen U ∧ (Z ∩ U).Nonempty ∧
      Nonempty (ImmersedStrata admissible target P r d (Z ∩ U))

theorem HasImmersedStrata.stratifications (H : HasImmersedStrata admissible target) :
    HasStratifications admissible target := by
  intro P ha
  refine ⟨(H P ha).1, ?_⟩
  intro r d hr Z hc hi
  obtain ⟨U,ho,hne,⟨F⟩⟩ := (H P ha).2 r d hr Z hc hi
  exact ⟨U,ho,hne,⟨F.toStratification⟩⟩

end Q473.CountBridge
