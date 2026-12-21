import RealLinear

open CategoryTheory AlgebraicGeometry

namespace Cartier473

variable {P : Scheme.{0}} {K : Type} [Field K] {m : ℕ}

set_option backward.isDefEq.respectTransparency false in
theorem germLinear04_eval (c : K →+* Γ(P, ⊤)) (a : Fin m → K)
    (V : P.affineOpens) (p : P) (hp : p ∈ V.1) (x : Fin m → Γ(P, V.1))
    (q : Fin m → P.presheaf.stalk p) (u : (P.presheaf.stalk p)ˣ)
    (hx : ∀ j, (P.presheaf.germ V.1 p hp).hom (x j) = q j * ↑(u⁻¹)) :
    (P.presheaf.germ V.1 p hp).hom (realLinear c a V x) =
      (∑ j, (P.presheaf.germ ⊤ p (by simp)).hom (c (a j)) * q j) * ↑(u⁻¹) := by
  unfold realLinear
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e := congrArg (fun f : Γ(P, ⊤) ⟶ P.presheaf.stalk p => f.hom (c (a j)))
    (P.presheaf.germ_res (homOfLE (show V.1 ≤ ⊤ from le_top)) p hp)
  rw [map_mul, hx j, ← mul_assoc]
  exact congrArg (fun b : P.presheaf.stalk p => b * q j * ↑(u⁻¹)) e

theorem germLinear04_transition (c : K →+* Γ(P, ⊤)) (a : Fin m → K)
    (V W : P.affineOpens) (p : P) (hp : p ∈ V.1) (hp' : p ∈ W.1)
    (x : Fin m → Γ(P, V.1)) (z : Fin m → Γ(P, W.1))
    (q : Fin m → P.presheaf.stalk p) (u v : (P.presheaf.stalk p)ˣ)
    (hx : ∀ j, (P.presheaf.germ V.1 p hp).hom (x j) = q j * ↑(u⁻¹))
    (hz : ∀ j, (P.presheaf.germ W.1 p hp').hom (z j) = q j * ↑(v⁻¹)) :
    (P.presheaf.germ V.1 p hp).hom (realLinear c a V x) =
      (P.presheaf.germ W.1 p hp').hom (realLinear c a W z) * ↑(v * u⁻¹) := by
  rw [germLinear04_eval c a V p hp x q u hx,
    germLinear04_eval c a W p hp' z q v hz, Units.val_mul,
    mul_assoc _ (↑(v⁻¹) : P.presheaf.stalk p), ← mul_assoc (↑(v⁻¹) : P.presheaf.stalk p),
    Units.inv_mul, one_mul]

end Cartier473
