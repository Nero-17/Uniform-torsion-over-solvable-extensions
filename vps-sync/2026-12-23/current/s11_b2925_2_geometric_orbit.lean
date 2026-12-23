import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Q473.CE74.GeometricOrbit2925

universe u

private theorem closed_of_components {Y : Type*} [TopologicalSpace Y] [NoetherianSpace Y]
    (A : Set Y) (stable : ∀ y ∈ A, connectedComponent y ⊆ A) : IsClosed A := by
  let T := {Z ∈ irreducibleComponents Y | Z ⊆ A}
  have ht : T.Finite := NoetherianSpace.finite_irreducibleComponents.subset (fun _ h => h.1)
  have e : A = ⋃ Z ∈ T, Z := by
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · intro hy
      refine ⟨irreducibleComponent y, ⟨irreducibleComponent_mem_irreducibleComponents y,
        ?_⟩, mem_irreducibleComponent⟩
      exact (isIrreducible_irreducibleComponent.isConnected.isPreconnected.subset_connectedComponent
        mem_irreducibleComponent).trans (stable y hy)
    · rintro ⟨Z, hZ, hy⟩
      exact hZ.2 hy
  rw [e]
  exact ht.isClosed_biUnion (fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1)

private theorem components_orbit {X Y : Type*} [TopologicalSpace X] [ConnectedSpace X]
    [TopologicalSpace Y] [NoetherianSpace Y] {I : Type*}
    (p : Y → X) (pc : IsClosedMap p) (ps : Function.Surjective p)
    (a : I → Y → Y) (ac : ∀ i, Continuous (a i)) (ap : ∀ i y, p (a i y) = p y)
    (fib : ∀ y z, p y = p z → ∃ i, a i y = z) (x y : Y) :
    ∃ i, a i x ∈ connectedComponent y := by
  let D := p '' connectedComponent y
  have hc : IsClosed D := pc _ isClosed_connectedComponent
  have ht : IsClosed (p ⁻¹' Dᶜ) := by
    apply closed_of_components
    intro b hb z hz
    change p b ∉ D at hb
    change p z ∉ D
    rintro ⟨w, hw, ew⟩
    obtain ⟨i, hi⟩ := fib z w ew.symm
    have hm : a i z ∈ connectedComponent (a i b) :=
      (ac i).image_connectedComponent_subset b ⟨z, hz, rfl⟩
    rw [hi] at hm
    have eq := (connectedComponent_eq hm).trans (connectedComponent_eq hw).symm
    exact hb ⟨a i b, by rw [← eq]; exact mem_connectedComponent, ap i b⟩
  have ho : IsOpen D := by
    apply isClosed_compl_iff.mp
    have ep : p '' (p ⁻¹' Dᶜ) = Dᶜ := by
      apply Set.Subset.antisymm (Set.image_preimage_subset _ _)
      intro z hz
      obtain ⟨w, rfl⟩ := ps z
      exact ⟨w, hz, rfl⟩
    rw [← ep]
    exact pc _ ht
  have hu : D = Set.univ :=
    IsClopen.eq_univ ⟨hc, ho⟩ ⟨p y, y, mem_connectedComponent, rfl⟩
  obtain ⟨z, hz, ez⟩ : p x ∈ D := by rw [hu]; exact Set.mem_univ _
  obtain ⟨i, hi⟩ := fib x z ez.symm
  exact ⟨i, by rw [hi]; exact hz⟩

variable (k : Type u) [Field k]
local notation "Ω" => AlgebraicClosure k
local notation "B" => Spec (CommRingCat.of k)
local notation "L" => Spec (CommRingCat.of Ω)
local notation "GalK" => (Ω ≃ₐ[k] Ω)

def base : L ⟶ B := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
def twist (σ : GalK) : L ⟶ L := Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)

@[reassoc (attr := simp)]
lemma twist_base (σ : GalK) : twist k σ ≫ base k = base k := by
  unfold twist base
  rw [← Spec.map_comp]
  congr 1
  ext a
  exact σ.commutes a

private lemma conjugate {R : Type u} [Field R]
    (u v : Spec (CommRingCat.of R) ⟶ L) (e : u ≫ base k = v ≫ base k) :
    ∃ σ : GalK, u ≫ twist k σ = v := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective u
  obtain ⟨b, rfl⟩ := Spec.map_surjective v
  unfold base at e
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff] at e
  letI : Algebra Ω R := a.hom.toAlgebra
  letI : Algebra k R := (a.hom.comp (algebraMap k Ω)).toAlgebra
  letI : IsScalarTower k Ω R := IsScalarTower.of_algebraMap_eq' rfl
  let φ : Ω →ₐ[k] R := { b.hom with
    commutes' := fun r => congrArg (fun h : CommRingCat.of k ⟶ CommRingCat.of R =>
      h.hom r) e.symm }
  refine ⟨φ.restrictNormal' Ω, ?_⟩
  unfold twist
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact φ.restrictNormal_commutes Ω r

abbrev geometricBaseChange (K : Type u) [Field K] {T : Scheme.{u}}
    (p : T ⟶ Spec (CommRingCat.of K)) : Scheme.{u} :=
  CategoryTheory.Limits.pullback p (base K)





def geometricAction {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (σ : GalK) : (geometricBaseChange k f) ⟶ (geometricBaseChange k f) := by
  refine CategoryTheory.Limits.pullback.lift (f := f) (g := base k) (pullback.fst f (base k) : geometricBaseChange k f ⟶ X) ((pullback.snd f (base k) : geometricBaseChange k f ⟶ L) ≫ twist k σ) ?_
  rw [Category.assoc, twist_base, pullback.condition]

@[reassoc (attr := simp)]
lemma act_fst {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (σ : GalK) : geometricAction k f σ ≫ (pullback.fst f (base k) : geometricBaseChange k f ⟶ X) = (pullback.fst f (base k) : geometricBaseChange k f ⟶ X) := pullback.lift_fst ..

@[reassoc (attr := simp)]
lemma act_snd {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (σ : GalK) : geometricAction k f σ ≫ (pullback.snd f (base k) : geometricBaseChange k f ⟶ L) = (pullback.snd f (base k) : geometricBaseChange k f ⟶ L) ≫ twist k σ := pullback.lift_snd ..

theorem fibre_transitive {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (x y : ↥(geometricBaseChange k f)) (h : (pullback.fst f (base k) : geometricBaseChange k f ⟶ X) x = (pullback.fst f (base k) : geometricBaseChange k f ⟶ X) y) :
    ∃ σ : GalK, geometricAction k f σ x = y := by
  obtain ⟨z, hz, hz'⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := (pullback.fst f (base k) : geometricBaseChange k f ⟶ X)) (g := (pullback.fst f (base k) : geometricBaseChange k f ⟶ X)) x y h
  let Z : Scheme.{u} := CategoryTheory.Limits.pullback (pullback.fst f (base k) : geometricBaseChange k f ⟶ X) (pullback.fst f (base k) : geometricBaseChange k f ⟶ X)
  let t := Z.fromSpecResidueField z
  let u := t ≫ pullback.fst (pullback.fst f (base k) : geometricBaseChange k f ⟶ X) (pullback.fst f (base k) : geometricBaseChange k f ⟶ X)
  let v := t ≫ pullback.snd (pullback.fst f (base k) : geometricBaseChange k f ⟶ X) (pullback.fst f (base k) : geometricBaseChange k f ⟶ X)
  have hv : u ≫ (pullback.fst f (base k) : geometricBaseChange k f ⟶ X) = v ≫ (pullback.fst f (base k) : geometricBaseChange k f ⟶ X) := by
    unfold u v
    rw [Category.assoc, Category.assoc, pullback.condition]
  have ec : (u ≫ (pullback.snd f (base k) : geometricBaseChange k f ⟶ L)) ≫ base k = (v ≫ (pullback.snd f (base k) : geometricBaseChange k f ⟶ L)) ≫ base k := by
    simp only [Category.assoc, ← pullback.condition (f := f) (g := base k)]
    rw [← Category.assoc, hv, Category.assoc]
  obtain ⟨σ, hσ⟩ := conjugate k (R := Z.residueField z) _ _ ec
  have e : u ≫ geometricAction k f σ = v := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, act_fst] using hv
    · simpa only [Category.assoc, act_snd] using hσ
  let w : Spec (Z.residueField z) := Classical.arbitrary _
  refine ⟨σ, ?_⟩
  have ew := congrArg (fun j : Spec (Z.residueField z) ⟶ (geometricBaseChange k f) => j w) e
  simpa only [u, v, t, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply,
    hz, hz'] using ew

theorem geometric_components_transitive {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [ConnectedSpace X] [LocallyOfFiniteType f]
    [QuasiCompact f] (x y : ↥(geometricBaseChange k f)) :
    ∃ σ : GalK, geometricAction k f σ x ∈ connectedComponent y := by
  haveI : IsIntegralHom (base k) := by
    unfold base
    apply IsIntegralHom.SpecMap_iff.mpr
    exact algebraMap_isIntegral_iff.mpr inferInstance
  haveI : CompactSpace ↥(geometricBaseChange k f) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f (base k) : geometricBaseChange k f ⟶ L)
  haveI : IsNoetherian (geometricBaseChange k f) := { __ := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f (base k) : geometricBaseChange k f ⟶ L) }
  have hs : Function.Surjective (pullback.fst f (base k) : geometricBaseChange k f ⟶ X) := by
    intro a
    let b : L := Classical.arbitrary _
    obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := f) (g := base k) a b (Subsingleton.elim _ _)
    exact ⟨z, hz⟩
  refine components_orbit (pullback.fst f (base k) : geometricBaseChange k f ⟶ X) ((pullback.fst f (base k) : geometricBaseChange k f ⟶ X)).isClosedMap hs (fun σ z => geometricAction k f σ z)
    (fun σ => (geometricAction k f σ).continuous) ?_ (fibre_transitive k f) x y
  intro σ z
  change (geometricAction k f σ ≫ (pullback.fst f (base k) : geometricBaseChange k f ⟶ X)) z = _
  rw [act_fst]

def geometricLift {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (s : B ⟶ X) (hs : s ≫ f = 𝟙 _) : L ⟶ (geometricBaseChange k f) :=
  pullback.lift (f := f) (g := base k) (base k ≫ s) (𝟙 _) (by simp [Category.assoc, hs])

theorem liftPoint_fixed {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) (s : B ⟶ X) (hs : s ≫ f = 𝟙 _) (w : L) (σ : GalK) :
    geometricAction k f σ (geometricLift k f s hs w) = geometricLift k f s hs w := by
  have e : geometricLift k f s hs ≫ geometricAction k f σ = twist k σ ≫ geometricLift k f s hs := by
    apply pullback.hom_ext <;> simp [geometricLift, Category.assoc]
  change (geometricLift k f s hs ≫ geometricAction k f σ) w = _
  rw [e, Scheme.Hom.comp_apply, Subsingleton.elim (twist k σ w) w]

theorem geometric_connected_of_rational_point {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) [ConnectedSpace X]
    [LocallyOfFiniteType f] [QuasiCompact f] (s : B ⟶ X) (hs : s ≫ f = 𝟙 _) :
    ConnectedSpace ↥(geometricBaseChange k f) := by
  let w : L := Classical.arbitrary _
  let x := geometricLift k f s hs w
  refine connectedSpace_iff_connectedComponent.mpr ⟨x, Set.eq_univ_of_forall ?_⟩
  intro y
  obtain ⟨σ, hσ⟩ := geometric_components_transitive k f x y
  have fixed : geometricAction k f σ x = x := liftPoint_fixed k f s hs w σ
  rw [fixed] at hσ
  rw [← connectedComponent_eq hσ]
  exact mem_connectedComponent

end Q473.CE74.GeometricOrbit2925

#print axioms Q473.CE74.GeometricOrbit2925.geometricBaseChange
#print axioms Q473.CE74.GeometricOrbit2925.geometric_components_transitive
#print axioms Q473.CE74.GeometricOrbit2925.geometric_connected_of_rational_point
