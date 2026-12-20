import Mathlib

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace Cartier473

set_option backward.isDefEq.respectTransparency.types false

theorem germ_ne_zero_of_dense (X : Scheme.{0}) (U : X.Opens) (s : Γ(X, U))
    (hd : ∀ V : X.Opens, V ≤ U → Nonempty V →
      ∃ y : X, y ∈ V ∧ ∃ hy : y ∈ U, X.presheaf.germ U y hy s ≠ 0)
    (x : X) (hx : x ∈ U) : X.presheaf.germ U x hx s ≠ 0 := by
  intro h
  obtain ⟨W, hxW, i, j, he⟩ := X.presheaf.germ_eq x hx hx s (0 : Γ(X, U))
    (h.trans (map_zero (X.presheaf.germ U x hx).hom).symm)
  obtain ⟨y, hyW, hy, hn⟩ := hd W i.le ⟨⟨x, hxW⟩⟩
  apply hn
  exact (X.presheaf.germ_res_apply i y hyW s).symm.trans
    (by rw [he]; exact (congrArg (X.presheaf.germ W y hyW)
      (map_zero (X.presheaf.map j.op).hom)).trans (map_zero (X.presheaf.germ W y hyW).hom))

theorem germ_ne_zero_of_dense_units (X : Scheme.{0}) (U : X.Opens) (s : Γ(X, U))
    (D : Set X) (hd : Dense D)
    (hu : ∀ y : X, y ∈ D → ∀ hy : y ∈ U, IsUnit (X.presheaf.germ U y hy s))
    (x : X) (hx : x ∈ U) : X.presheaf.germ U x hx s ≠ 0 := by
  refine germ_ne_zero_of_dense X U s ?_ x hx
  intro V hV hne
  obtain ⟨z⟩ := hne
  obtain ⟨y, hy, hD⟩ := hd.inter_open_nonempty V V.isOpen ⟨z.val, z.property⟩
  exact ⟨y, hy, hV hy, (hu y hD (hV hy)).ne_zero⟩

end Cartier473
