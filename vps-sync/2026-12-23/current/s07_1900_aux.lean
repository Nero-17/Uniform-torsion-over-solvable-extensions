import Q473.Group.Derived
import Q473.Main.Fixed

namespace Q473.Prime1900
open Q473.GroupTheory Q473.Main

theorem torsion_orbit_image
    {G X V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup X]
    {p : ℕ} [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (a : G → X ≃+ X) (ρ : G →* (V ≃ₗ[ZMod p] V))
    (lc : IsLocallyConstant (fun g => ρ g))
    (e : division X p →+ V) (inj : Function.Injective e)
    (compat : ∀ g (x y : division X p), a g x = (y : X) → ρ g (e x) = e y)
    (x : X) (hx : x ≠ 0) (hp : p • x = 0)
    (h : ℕ) (fix : fixedAt a h x) :
    let v := e ⟨x, hp⟩
    let f := orbitSpanAction ρ v
    orbitSpan ρ v ≠ ⊥ ∧ Finite f.range ∧ Group.IsSolvable f.range ∧
      Function.Surjective f.rangeRestrict ∧
      (∀ [TopologicalSpace f.range], Continuous f.rangeRestrict) ∧
      Subgroup.derivedSeries f.range h = ⊥ := by
  let t : division X p := ⟨x, hp⟩
  let v := e t
  let f := orbitSpanAction ρ v
  have nz : v ≠ 0 := by
    intro he
    have ht : t = 0 := inj (he.trans (map_zero e).symm)
    exact hx (congrArg (fun y : division X p => (y : X)) ht)
  have hv : ∀ g ∈ Subgroup.derivedSeries G h, ρ g v = v :=
    fun g hg => compat g t t (fix g hg)
  refine ⟨orbitSpan_ne_bot ρ v nz, ?_, isSolvable_orbitSpanAction_range ρ v h hv,
    f.rangeRestrict_surjective, ?_, (derivedSeries_orbitSpanAction_eq_bot_iff ρ v h).mpr hv⟩
  · apply Finite.of_injective (fun r : f.range => fun y : orbitSpan ρ v => r.val y)
    intro r s he
    apply Subtype.ext
    apply LinearEquiv.ext
    exact fun y => congrFun he y
  · intro τ
    apply IsLocallyConstant.continuous
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [lc.eventually_eq g] with k hk
    apply Subtype.ext
    apply LinearEquiv.ext
    intro y
    apply Subtype.ext
    exact congrArg (fun u : V ≃ₗ[ZMod p] V => u (y : V)) hk

end Q473.Prime1900
