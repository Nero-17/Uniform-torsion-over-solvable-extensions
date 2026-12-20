import RealPower

open CategoryTheory AlgebraicGeometry

namespace Cartier473

/-- The ambient ideal of the marked divisor is the kernel of its composite
embedding. The group equations vanish on the divisor. -/
theorem marked_equations {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P) :
    i.ker ≤ (d ≫ i).ker :=
  d.le_ker_comp i

/-- Use the two Hilbert embeddings directly, without identifying the source
with the canonical subscheme presentation of its image. -/
theorem marked_ambient_power {D X P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    (H : P.IdealSheafData) (U : P.affineOpens) (W : X.affineOpens)
    (h : W.1 ≤ i ⁻¹ᵁ U.1) (N : ℕ)
    (eqn : ((d ≫ i).ker.ideal U) ^ (2 * N) ⊔ i.ker.ideal U =
      H.ideal U ⊔ i.ker.ideal U) :
    (((d ≫ i).ker.comap i) ^ (2 * N)).ideal W = (H.comap i).ideal W := by
  exact family_ideal_power_chart i ((d ≫ i).ker.comap i) H U W h
    ((d ≫ i).ker.ideal U) N ((d ≫ i).ker.cartier473_pull i U W h) eqn

theorem marked_ambient_cartier {D X Y P : Scheme.{0}} (d : D ⟶ X) (i : X ⟶ P)
    (f : X ⟶ Y) [Smooth f] [AlgebraicGeometry.IsIntegral Y]
    (H : P.IdealSheafData) (N : ℕ) (hN : 0 < N)
    (avoids : ∀ C ∈ irreducibleComponents X, ¬ C ⊆ ((H.comap i).support : Set X))
    (tests : ∀ x : X, ∃ U : P.affineOpens, i x ∈ U.1 ∧
      ((d ≫ i).ker.ideal U) ^ (2 * N) ⊔ i.ker.ideal U = H.ideal U ⊔ i.ker.ideal U ∧
      ∃ s : Γ(P, U.1), H.ideal U = Ideal.span {s})
    (p : X) (V : X.affineOpens) (hp : p ∈ V.1) :
    ∃ a : X.presheaf.stalk p,
      Ideal.map (X.presheaf.germ V.1 p hp).hom
        (((d ≫ i).ker.comap i).ideal V) = Ideal.span {a} ∧
      Function.Injective (fun t : X.presheaf.stalk p => a * t) := by
  refine pullback_cartier_chartwise f i ((d ≫ i).ker.comap i) H N hN avoids ?_ p V hp
  intro x
  obtain ⟨U, hx, eqn, s, hs⟩ := tests x
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hsub⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ (i ⁻¹ᵁ U.1 : X.Opens) from hx) (i ⁻¹ᵁ U.1).isOpen
  refine ⟨U, ⟨W, hW⟩, hxW, hsub, marked_ambient_power d i H U ⟨W, hW⟩ hsub N eqn,
    s, ?_⟩
  intro t
  rw [hs, Ideal.mem_span_singleton]

end Cartier473
