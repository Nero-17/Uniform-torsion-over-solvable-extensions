import Mathlib
open AlgebraicGeometry CategoryTheory TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
namespace Q473.CE74.ZeroAffine2574
noncomputable section
universe u
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {B : Scheme.{u}} {K : Type u} [Field K]
    (p : B ⟶ Spec (CommRingCat.of K)) (L : B.Modules)

def scalar : K →+* Γ(B,⊤) :=
  p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom

theorem finite_scalar [IsFinite p] : (scalar p).Finite :=
  p.finite_appTop.comp (RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv).surjective)

theorem discrete [IsFinite p] : DiscreteTopology B := by
  letI : Algebra K Γ(B,⊤) := (scalar p).toAlgebra
  haveI : Module.Finite K Γ(B,⊤) := finite_scalar p
  haveI : IsArtinianRing Γ(B,⊤) := IsArtinianRing.of_finite K _
  haveI : IsAffine B := isAffine_of_isAffineHom p
  haveI : DiscreteTopology (Spec Γ(B,⊤)) :=
    inferInstanceAs (DiscreteTopology (PrimeSpectrum Γ(B,⊤)))
  exact B.isoSpec.hom.homeomorph.symm.discreteTopology

def LocallyFramed : Prop :=
  ∀ x : B, ∃ U : B.Opens, x ∈ U ∧
    ∀ V : B.Opens, V ≤ U → Nonempty (Γ(B,V) ≃ₗ[Γ(B,V)] Γ(L,V))

private theorem frame_top [DiscreteTopology B] (h : LocallyFramed L) :
    Nonempty (Γ(B,⊤) ≃ₗ[Γ(B,⊤)] Γ(L,⊤)) := by
  classical
  let U : B → B.Opens := fun x => ⟨{x}, isOpen_discrete _⟩
  have cov : ⊤ ≤ iSup U := fun x _ => Opens.mem_iSup.mpr ⟨x, Set.mem_singleton x⟩
  have dis (x y : B) (hxy : x ≠ y) : U x ⊓ U y ≤ iSup (fun _ : Empty => (⊥ : B.Opens)) := by
    intro z hz
    exact (hxy ((show z = x from hz.1).symm.trans (show z = y from hz.2))).elim
  have bases (x : B) : Nonempty (Γ(B,U x) ≃ₗ[Γ(B,U x)] Γ(L,U x)) := by
    obtain ⟨W, hx, hw⟩ := h x
    apply hw
    intro y hy
    exact (show y = x from hy).symm ▸ hx
  let e := fun x => (bases x).some
  let v := fun x => e x 1
  have compat : TopCat.Presheaf.IsCompatible L.presheaf U v := by
    intro x y
    by_cases hxy : x = y
    · subst y; rfl
    exact TopCat.Sheaf.eq_of_locally_eq' ⟨L.presheaf, L.isSheaf⟩
      (fun _ : Empty => (⊥ : B.Opens)) _ (fun i => isEmptyElim i) (dis x y hxy)
      _ _ (fun i => isEmptyElim i)
  obtain ⟨s, hs, _⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨L.presheaf, L.isSheaf⟩
    U ⊤ (fun _ => homOfLE le_top) cov v compat
  let a : Γ(B,⊤) →ₗ[Γ(B,⊤)] Γ(L,⊤) := LinearMap.toSpanSingleton _ _ s
  have res (r : Γ(B,⊤)) (x : B) :
      L.presheaf.map (homOfLE (show U x ≤ ⊤ from le_top)).op (a r) =
      e x (B.presheaf.map (homOfLE le_top).op r) := by
    change L.presheaf.map (homOfLE (show U x ≤ ⊤ from le_top)).op (r • s) = _
    rw [L.map_smul, hs x]
    unfold v
    rw [← _root_.map_smul, smul_eq_mul, mul_one]
  refine ⟨LinearEquiv.ofBijective a ⟨?_, ?_⟩⟩
  · intro r t he
    refine TopCat.Sheaf.eq_of_locally_eq' B.sheaf U ⊤ (fun _ => homOfLE le_top) cov r t ?_
    intro x
    apply (e x).injective
    have hh := res r x
    rw [he] at hh
    exact hh.symm.trans (res t x)
  · intro z
    let c := fun x => (e x).symm
      (L.presheaf.map (homOfLE (show U x ≤ ⊤ from le_top)).op z)
    have hc : TopCat.Presheaf.IsCompatible B.presheaf U c := by
      intro x y
      by_cases hxy : x = y
      · subst y; rfl
      exact TopCat.Sheaf.eq_of_locally_eq' B.sheaf
        (fun _ : Empty => (⊥ : B.Opens)) _ (fun i => isEmptyElim i) (dis x y hxy)
        _ _ (fun i => isEmptyElim i)
    obtain ⟨r, hr, _⟩ := TopCat.Sheaf.existsUnique_gluing' B.sheaf U ⊤
      (fun _ => homOfLE le_top) cov c hc
    refine ⟨r, TopCat.Sheaf.eq_of_locally_eq' ⟨L.presheaf, L.isSheaf⟩ U ⊤
      (fun _ => homOfLE le_top) cov _ _ ?_⟩
    intro x
    exact (res r x).trans ((congrArg (e x) (hr x)).trans ((e x).apply_symm_apply _))

theorem zero_affine [IsFinite p] (h : LocallyFramed L) :
    letI : Algebra K Γ(B,⊤) := (scalar p).toAlgebra
    letI : Module K Γ(L,⊤) := Module.compHom _ (scalar p)
    IsAffine B ∧ Module.Finite K Γ(B,⊤) ∧ Module.Invertible Γ(B,⊤) Γ(L,⊤) ∧
      IsScalarTower K Γ(B,⊤) Γ(L,⊤) ∧ Module.Finite K Γ(L,⊤) := by
  letI : Algebra K Γ(B,⊤) := (scalar p).toAlgebra
  letI : Module K Γ(L,⊤) := Module.compHom _ (scalar p)
  haveI : DiscreteTopology B := discrete p
  haveI : Module.Finite K Γ(B,⊤) := finite_scalar p
  haveI : Module.Invertible Γ(B,⊤) Γ(L,⊤) := .congr (frame_top L h).some
  haveI : IsScalarTower K Γ(B,⊤) Γ(L,⊤) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact ⟨isAffine_of_isAffineHom p, inferInstance, inferInstance, inferInstance,
    Module.Finite.trans Γ(B,⊤) _⟩

theorem restrict_scalars {k : Type u} [Field k] [Algebra k K] [Module.Finite k K]
    [IsFinite p] (h : LocallyFramed L) :
    letI : Module K Γ(L,⊤) := Module.compHom _ (scalar p)
    letI : Module k Γ(L,⊤) := Module.compHom _ ((scalar p).comp (algebraMap k K))
    IsScalarTower k K Γ(L,⊤) ∧ Module.Finite k Γ(L,⊤) ∧
      ∀ (r : k) (s : Γ(L,⊤)), r • s = scalar p (algebraMap k K r) • s := by
  letI : Module K Γ(L,⊤) := Module.compHom _ (scalar p)
  letI : Module k Γ(L,⊤) := Module.compHom _ ((scalar p).comp (algebraMap k K))
  haveI : Module.Finite K Γ(L,⊤) := (zero_affine p L h).2.2.2.2
  haveI : IsScalarTower k K Γ(L,⊤) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact ⟨inferInstance, Module.Finite.trans K _, fun _ _ => rfl⟩
end
end Q473.CE74.ZeroAffine2574
