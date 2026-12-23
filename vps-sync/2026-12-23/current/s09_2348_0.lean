import Q473.DepthBridge.Primitive
import Q473.Main.Fixed

namespace Q473.CE74.TowerPoint

open Q473.Limit Q473.DepthBridge

theorem primitive_fixed {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N]
    {G U A : Type*} [Group G] [Group U] [TopologicalSpace U] [AddCommGroup A]
    (h k : ℕ) (hk : 0 < k) (ρ : G → (A ≃+ A))
    (f : G →* U) (hf : Function.Surjective f)
    (e : A ≃+ (N → ZMod (p ^ k)))
    (act : U → (N → ZMod (p ^ k)) → (N → ZMod (p ^ k)))
    (cont : ∀ v, IsClosed {u : U | act u v = v})
    (equiv : ∀ g y, act (f g) (e y) = e (ρ g y))
    (x : A) (ord : addOrderOf x = p ^ k) (fixed : Q473.Main.fixedAt ρ h x) :
    ∃ v : ↥(padicLattice p N), padicReduction p N 1 v ≠ 0 ∧
      padicReduction p N k v = e x ∧
      ∀ u ∈ closure (Subgroup.derivedSeries U h : Set U),
        act u (padicReduction p N k v) = padicReduction p N k v := by
  have hv : addOrderOf (e x) = p ^ k := by
    refine Eq.trans ?_ ord
    apply Nat.dvd_antisymm
    · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
    · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      apply e.injective
      rw [map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  obtain ⟨v, hvx, prim⟩ := exists_primitive_lift p N hk (e x) hv
  refine ⟨v, prim, hvx, ?_⟩
  rw [hvx]
  have fix := Q473.Main.fixedAt_of_surjective ρ f hf h fixed (e x) act
    (fun g hg => by rw [equiv, hg])
  have closed : IsClosed {u : U | act u (e x) = e x} :=
    cont (e x)
  exact fun u hu => closure_minimal (fun g hg => fix g hg) closed hu

end Q473.CE74.TowerPoint
