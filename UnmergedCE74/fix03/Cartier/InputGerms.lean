import RealGerms

open AlgebraicGeometry CategoryTheory

namespace Cartier473

theorem regular_of_generator_dvd {R : Type*} [CommRing R] {a b : R}
    (reg : Function.Injective (fun t : R => a * t)) (d : b ∣ a) :
    Function.Injective (fun t : R => b * t) := by
  obtain ⟨c, rfl⟩ := d
  intro x y e
  change b * x = b * y at e
  apply reg
  change b * c * x = b * c * y
  rw [mul_comm b c, mul_assoc, mul_assoc, e]

set_option backward.isDefEq.respectTransparency false in
theorem family_input_germs {X Y : Scheme.{0}} {ι : Type*}
    (f : X ⟶ Y) [Smooth f] [AlgebraicGeometry.IsIntegral Y]
    (I H : X.IdealSheafData) (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ j, x ∈ (U j).1) (N : ℕ) (hN : 0 < N)
    (s : ∀ j, Γ(X, (U j).1))
    (power : ∀ j, (I.ideal (U j)) ^ (2 * N) = H.ideal (U j))
    (eqs : ∀ j, H.ideal (U j) = Ideal.span {s j})
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X))
    (x : X) (V : X.affineOpens) (hx : x ∈ V.1) :
    ∃ j, ∃ hj : x ∈ (U j).1,
      (Ideal.map (X.presheaf.germ V.1 x hx).hom (I.ideal V)) ^ (2 * N) =
        Ideal.span {(X.presheaf.germ (U j).1 x hj).hom (s j)} ∧
      (∃ a : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ V.1 x hx).hom (I.ideal V) = Ideal.span {a}) ∧
      ∀ b : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ V.1 x hx).hom (I.ideal V) = Ideal.span {b} →
        Function.Injective (fun t : X.presheaf.stalk x => b * t) := by
  obtain ⟨j, hj, he, hr⟩ :=
    family_germs_regular_hyperplane f I H U cover N s power eqs avoids x V hx
  obtain ⟨a, ha, hreg⟩ := Q473Plus.Effect.Payload.HilbertGroup.cartier_of_power_local
    (Ideal.map (X.presheaf.germ V.1 x hx).hom (I.ideal V))
    (2 * N) (by omega) ((X.presheaf.germ (U j).1 x hj).hom (s j)) hr he
  refine ⟨j, hj, he, ⟨a, ha⟩, ?_⟩
  intro b hb
  apply regular_of_generator_dvd hreg
  rw [← Ideal.mem_span_singleton, ← hb, ha]
  exact Ideal.subset_span (Set.mem_singleton a)

end Cartier473
