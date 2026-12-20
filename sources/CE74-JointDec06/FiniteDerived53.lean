import Mathlib

namespace Q473Plus.Cad

open scoped commutatorElement

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def D (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | n + 1 => ⁅D H n, D H n⁆.topologicalClosure

private theorem map_closed_stage (H : Subgroup G) (e : G ≃* G)
    (he : Continuous e) (hi : Continuous e.symm) :
    H.topologicalClosure.map e.toMonoidHom =
      (H.map e.toMonoidHom).topologicalClosure := by
  let f : G ≃ₜ G := ⟨e.toEquiv, he, hi⟩
  apply SetLike.coe_injective
  change f '' closure (H : Set G) = closure (f '' (H : Set G))
  exact f.image_closure _

theorem map_D (H : Subgroup G) (e : G ≃* G)
    (he : Continuous e) (hi : Continuous e.symm) (n : ℕ) :
    (D H n).map e.toMonoidHom = D (H.map e.toMonoidHom) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [D, D, map_closed_stage _ e he hi, Subgroup.map_commutator, ih]

end Q473Plus.Cad
