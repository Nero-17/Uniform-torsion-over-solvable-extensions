import InputGerms

open AlgebraicGeometry CategoryTheory

namespace Cartier473

theorem regular_generator_under_equiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) (a : R) (ha : Function.Injective (fun t : R => a * t)) :
    Function.Injective (fun t : S => e a * t) := by
  intro x y h
  apply e.symm.injective
  apply ha
  simpa only [map_mul, RingEquiv.symm_apply_apply] using congrArg e.symm h

set_option backward.isDefEq.respectTransparency false in
theorem restrict_family_input_germs {X Y : Scheme.{0}} {ι : Type*}
    (f : X ⟶ Y) [Smooth f] [AlgebraicGeometry.IsIntegral Y]
    (I H : X.IdealSheafData) (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ j, x ∈ (U j).1) (N : ℕ) (hN : 0 < N)
    (s : ∀ j, Γ(X, (U j).1))
    (power : ∀ j, (I.ideal (U j)) ^ (2 * N) = H.ideal (U j))
    (eqs : ∀ j, H.ideal (U j) = Ideal.span {s j})
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X))
    (x : X) (V : X.affineOpens) (hx : x ∈ V.1)
    {S : Type*} [CommRing S] (e : X.presheaf.stalk x ≃+* S) :
    ∃ a : X.presheaf.stalk x, Function.Injective (fun t : S => e a * t) ∧
      ∀ (W : X.affineOpens) (hw : x ∈ W.1),
        Ideal.map e.toRingHom
          (Ideal.map (X.presheaf.germ W.1 x hw).hom (I.ideal W)) =
            Ideal.span {e a} := by
  obtain ⟨_, _, _, ⟨a, ha⟩, reg⟩ :=
    family_input_germs f I H U cover N hN s power eqs avoids x V hx
  refine ⟨a, regular_generator_under_equiv e a (reg a ha), ?_⟩
  intro W hw
  rw [I.cartier473_germ_eq (U := W) (V := V) hw hx, ha,
    Ideal.map_span, Set.image_singleton]
  <;> rfl

end Cartier473
