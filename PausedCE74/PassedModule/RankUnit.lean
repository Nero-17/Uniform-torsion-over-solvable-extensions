import InputUnit

open AlgebraicGeometry CategoryTheory

namespace Cartier473

theorem regularIdealFrame {R : Type*} [CommRing R] (J : Ideal R) (a : R)
    (gen : J = Ideal.span {a})
    (reg : Function.Injective (fun t : R => a * t)) :
    ∃ e : R ≃ₗ[R] J, ∀ t : R, (e t : R) = a * t := by
  let f : R →ₗ[R] J :=
    { toFun := fun t => ⟨a * t, by
        rw [gen]
        exact Ideal.mem_span_singleton.mpr ⟨t, rfl⟩⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact mul_add a x y
      map_smul' := by
        intro x y
        apply Subtype.ext
        change a * (x * y) = x * (a * y)
        exact mul_left_comm a x y }
  have bij : Function.Bijective f := by
    constructor
    · intro x y h
      exact reg (congrArg (fun z : J => (z : R)) h)
    · intro y
      have hy : (y : R) ∈ Ideal.span {a} := (le_of_eq gen) y.property
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hy
      exact ⟨t, Subtype.ext ht.symm⟩
  exact ⟨LinearEquiv.ofBijective f bij, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem rankUnit {X Y : Scheme.{0}} (f : X ⟶ Y)
    [Smooth f] [AlgebraicGeometry.IsIntegral Y] {ι : Type*}
    (I H : X.IdealSheafData) (U : ι → X.affineOpens)
    (cover : ∀ x : X, ∃ j, x ∈ (U j).1) (N : ℕ) (hn : 0 < N)
    (eqs : ∀ j, (I.ideal (U j)) ^ (2 * N) = H.ideal (U j))
    (s : ∀ j, Γ(X, (U j).1))
    (hs : ∀ j, H.ideal (U j) = Ideal.span {s j})
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X))
    (p : X) (V : X.affineOpens) (hp : p ∈ V.1) :
    ∃ e : X.presheaf.stalk p ≃ₗ[X.presheaf.stalk p]
        ↥(Ideal.map (X.presheaf.germ V.1 p hp).hom (I.ideal V)),
      ∃ j, ∃ hj : p ∈ (U j).1, ∃! u : (X.presheaf.stalk p)ˣ,
        (X.presheaf.germ (U j).1 p hj).hom (s j) =
          (e 1 : X.presheaf.stalk p) ^ (2 * N) * (u : X.presheaf.stalk p) := by
  obtain ⟨a, gen, reg, j, hj, unit⟩ := inputUnit f I H U cover N hn eqs s hs avoids p V hp
  obtain ⟨e, he⟩ := regularIdealFrame _ a gen reg
  refine ⟨e, j, hj, ?_⟩
  rw [he 1, mul_one]
  exact unit

end Cartier473

