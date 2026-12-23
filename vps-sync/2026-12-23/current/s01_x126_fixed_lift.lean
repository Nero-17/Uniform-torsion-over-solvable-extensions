import s01_x126_factor_order
import s09_2348_0

namespace Q473Plus.Exact.FactorOrder126
open Q473.Limit Q473.Main Q473.CE74.TowerPoint

variable {A G U : Type*} [AddCommGroup A] [Group G] [Group U] [TopologicalSpace U]

private theorem order_val (P : AddSubgroup A) (x : P) :
    addOrderOf x.val = addOrderOf x := by
  change addOrderOf (P.subtype x) = addOrderOf x
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    apply Subtype.ext
    change P.subtype (addOrderOf (P.subtype x) • x) = P.subtype 0
    rw [map_nsmul, addOrderOf_nsmul_eq_zero, map_zero]

theorem fixed_lift {p g : ℕ} [Fact p.Prime] (h : ℕ)
    (ρ : G → (A ≃+ A)) (P : AddSubgroup A)
    (fixed : ∀ x : P, fixedAt ρ h x.val)
    (e : Fin (2*g) → ℕ) (fac : Nonempty (P ≃+ (∀ j, ZMod (p ^ e j))))
    (j : Fin (2*g)) (hk : 0 < e j)
    (T : AddSubgroup A) (mem : ∀ z : A, z ∈ T ↔ p ^ e j • z = 0)
    (τ : G → (T ≃+ T)) (compat : ∀ σ (y : T), (τ σ y).val = ρ σ y.val)
    (f : G →* U) (hf : Function.Surjective f)
    (c : T ≃+ (Fin (2*g) → ZMod (p ^ e j)))
    (act : U → (Fin (2*g) → ZMod (p ^ e j)) → (Fin (2*g) → ZMod (p ^ e j)))
    (closed : ∀ v, IsClosed {u : U | act u v = v})
    (eqv : ∀ σ y, act (f σ) (c y) = c (τ σ y)) :
    ∃ (x : P) (y : T) (v : ↥(padicLattice p (Fin (2*g)))),
      y.val = x.val ∧ addOrderOf x = p ^ e j ∧ addOrderOf x.val = p ^ e j ∧
      addOrderOf y = p ^ e j ∧ fixedAt τ h y ∧
      padicReduction p (Fin (2*g)) 1 v ≠ 0 ∧
      padicReduction p (Fin (2*g)) (e j) v = c y ∧
      ∀ u ∈ closure (Subgroup.derivedSeries U h : Set U),
        act u (padicReduction p (Fin (2*g)) (e j) v) =
          padicReduction p (Fin (2*g)) (e j) v := by
  obtain ⟨x, hx⟩ := exact_point fac j
  have ho := (order_val P x).trans hx
  have hz : x.val ∈ T := (mem x.val).mpr
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho))
  let y : T := ⟨x.val, hz⟩
  have hy : addOrderOf y = p ^ e j := (order_val T y).symm.trans ho
  have fy : fixedAt τ h y := by
    intro σ hσ
    apply Subtype.ext
    rw [compat]
    exact fixed x σ hσ
  obtain ⟨v, hv⟩ := primitive_fixed h (e j) hk τ f hf c act closed eqv y hy fy
  exact ⟨x, y, v, rfl, hx, ho, hy, fy, hv⟩

end Q473Plus.Exact.FactorOrder126
