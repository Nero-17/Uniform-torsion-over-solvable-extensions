import Cartier473Stalk
import HilbertUniversalPower

open AlgebraicGeometry CategoryTheory

namespace Cartier473

variable {X : Scheme.{0}}

/-- The chart used for a fibre test need not be the one used for descent. -/
theorem familyGermEq (I J : X.IdealSheafData)
    (test : ∀ x : X, ∃ U : X.affineOpens, ∃ hx : x ∈ U.1,
      Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) =
      Ideal.map (X.presheaf.germ U.1 x hx).hom (J.ideal U))
    (V : X.affineOpens) (x : X) (hx : x ∈ V.1) :
    Ideal.map (X.presheaf.germ V.1 x hx).hom (I.ideal V) =
    Ideal.map (X.presheaf.germ V.1 x hx).hom (J.ideal V) := by
  obtain ⟨U, hu, h⟩ := test x
  exact (I.cartier473_germ_eq (U := V) (V := U) hx hu).trans
    (h.trans (J.cartier473_germ_eq (U := U) (V := V) hu hx))

/-- Clear the germ denominator outside a chosen maximal ideal.
The chart witness records which point realizes that maximal ideal. -/
theorem familyStalkExt (I J : X.IdealSheafData)
    (charts : ∀ (V : X.affineOpens) (m : Ideal Γ(X, V.1)), m.IsMaximal →
      ∃ x : X, ∃ hx : x ∈ V.1, ∀ (K : Ideal Γ(X, V.1)) (s : Γ(X, V.1)),
        (X.presheaf.germ V.1 x hx).hom s ∈
          Ideal.map (X.presheaf.germ V.1 x hx).hom K →
        ∃ t : Γ(X, V.1), t ∉ m ∧ t * s ∈ K)
    (test : ∀ x : X, ∃ U : X.affineOpens, ∃ hx : x ∈ U.1,
      Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U) =
      Ideal.map (X.presheaf.germ U.1 x hx).hom (J.ideal U)) :
    I = J := by
  have incl : ∀ (A B : X.IdealSheafData), (∀ (V : X.affineOpens)
      (x : X) (hx : x ∈ V.1), Ideal.map (X.presheaf.germ V.1 x hx).hom (A.ideal V) =
      Ideal.map (X.presheaf.germ V.1 x hx).hom (B.ideal V)) → A ≤ B := by
    intro A B h V s hs
    let D : Ideal Γ(X, V.1) :=
      { carrier := {t | t * s ∈ B.ideal V}
        zero_mem' := by simp
        add_mem' := by
          intro a b ha hb
          change (a + b) * s ∈ B.ideal V
          rw [add_mul]
          exact (B.ideal V).add_mem ha hb
        smul_mem' := by
          intro a b hb
          change (a * b) * s ∈ B.ideal V
          rw [mul_assoc]
          exact (B.ideal V).mul_mem_left a hb }
    by_contra hn
    have proper : D ≠ ⊤ := by
      intro e
      have one : (1 : Γ(X, V.1)) ∈ D := by rw [e]; trivial
      change 1 * s ∈ B.ideal V at one
      exact hn (by simpa using one)
    obtain ⟨m, hm, hDm⟩ := Ideal.exists_le_maximal D proper
    obtain ⟨x, hx, clearDen⟩ := charts V m hm
    obtain ⟨t, ht, hts⟩ := clearDen (B.ideal V) s (by
      rw [← h V x hx]
      exact Ideal.mem_map_of_mem _ hs)
    exact ht (hDm (show t ∈ D from hts))
  exact le_antisymm (incl I J (familyGermEq I J test))
    (incl J I (fun V x hx => (familyGermEq I J test V x hx).symm))

end Cartier473
