import MarkedRamifiedLayer473

open AlgebraicGeometry
namespace Cartier473.MarkedRestriction

theorem stalk_cartier_layer (X : Scheme.{0}) (U : X.Opens) (p : X) (hp : p ∈ U)
    (a z : Γ(X, U)) (u : Γ(X, U)ˣ) (e j : ℕ)
    (eqn : a = z ^ e * (u : Γ(X, U)))
    (x : ↥((Ideal.span ({X.presheaf.germ U p hp a} :
      Set (X.presheaf.stalk p))) ^ j)) :
    (X.presheaf.germ U p hp z) ^ (e * j) ∣ x.val ∧
      (layerMap (Ideal.span ({X.presheaf.germ U p hp a} :
        Set (X.presheaf.stalk p))) j x = 0 ↔
        (X.presheaf.germ U p hp z) ^ (e * j + e) ∣ x.val) := by
  let f : Γ(X, U) →+* X.presheaf.stalk p := (X.presheaf.germ U p hp).hom
  have hu : IsUnit (f (u : Γ(X, U))) := u.isUnit.map f
  have ha : f a = f z ^ e * f (u : Γ(X, U)) := by
    rw [eqn, map_mul, map_pow]
  refine ⟨(ramified_power_mem _ _ _ e j hu ha x.val).mp x.property, ?_⟩
  rw [layer_kernel, ← Nat.mul_succ]
  exact ramified_power_mem _ _ _ e (j + 1) hu ha x.val

theorem stalk_cartier_restriction_zero (X : Scheme.{0}) (p : X)
    (a b : X.presheaf.stalk p) (j : ℕ)
    (regular : ∀ c d : X.presheaf.stalk p, a * c = a * d → c = d)
    (x : ↥((Ideal.span ({a} : Set (X.presheaf.stalk p))) ^ j))
    (coeff : x.val = a ^ j * b) :
    layerMap (Ideal.span ({a} : Set (X.presheaf.stalk p))) j x = 0 ↔
      Ideal.Quotient.mk (Ideal.span ({a} : Set (X.presheaf.stalk p))) b = 0 := by
  rw [layer_kernel, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, coeff]
  exact principal_layer a b regular j

end Cartier473.MarkedRestriction
