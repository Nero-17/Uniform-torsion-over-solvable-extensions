import Q473.Main.Fixed

namespace Q473.TorsCoord1900
open Q473.Main Matrix Filter
open scoped Topology

variable {Γ X : Type*} [Group Γ] [TopologicalSpace Γ] [AddCommGroup X]
  {ℓ g : ℕ} [Fact ℓ.Prime] [Module (ZMod ℓ) (division X ℓ)]

def torsionAction (a : Γ → (X ≃+ X)) (s : Γ) (x : division X ℓ) :
    division X ℓ :=
  ⟨a s x, by
    change ℓ • a s (x : X) = 0
    rw [← map_nsmul, show ℓ • (x : X) = 0 from x.property, map_zero]⟩

theorem pointcont (a : Γ → (X ≃+ X))
    (b : Module.Basis (Fin (2*g)) (ZMod ℓ) (division X ℓ))
    (A : Γ →* (Matrix (Fin (2*g)) (Fin (2*g)) (ZMod ℓ))ˣ)
    (act : ∀ s (x y : division X ℓ), a s x = (y : X) →
      (A s).val *ᵥ b.equivFun x = b.equivFun y)
    [TopologicalSpace (division X ℓ)] [DiscreteTopology (division X ℓ)]
    (hc : ∀ x : division X ℓ, Continuous (fun s => torsionAction a s x))
    [TopologicalSpace (Matrix (Fin (2*g)) (Fin (2*g)) (ZMod ℓ))ˣ] :
    IsLocallyConstant (⇑A) ∧ Continuous A ∧ Continuous A.rangeRestrict := by
  letI : Finite (division X ℓ) := Finite.of_injective b.equivFun b.equivFun.injective
  have lc : IsLocallyConstant (⇑A) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    have h : ∀ᶠ t in 𝓝 s, ∀ x : division X ℓ,
        torsionAction a t x = torsionAction a s x :=
      Filter.eventually_all.mpr fun x =>
        ((IsLocallyConstant.iff_continuous _).mpr (hc x)).eventually_eq s
    filter_upwards [h] with t ht
    apply Units.ext
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := b.equivFun.surjective v
    change (A t).val *ᵥ b.equivFun x = (A s).val *ᵥ b.equivFun x
    rw [act t x (torsionAction a t x) rfl, act s x (torsionAction a s x) rfl, ht x]
  refine ⟨lc, lc.continuous, ?_⟩
  exact lc.continuous.subtype_mk (fun s => show A s ∈ A.range from ⟨s, rfl⟩)

end Q473.TorsCoord1900
