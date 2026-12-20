import TowerExactHilbert
namespace Q473Plus.Cad
theorem tower_coordinate_exact_ring {R : Type} [CommRing R] [Algebra ℂ R]
    (x : R) (V W : Submodule ℂ R)
    (hx : Function.Injective (fun p : R => x * p))
    (h : ∀ p : R, x * p ∈ W ↔ p ∈ V) :
    ∃ i : V →ₗ[ℂ] W, Function.Injective i ∧ LinearMap.range i =
      LinearMap.ker ((Ideal.Quotient.mkₐ ℂ (Ideal.span {x})).toLinearMap.comp W.subtype) := by
  let i : V →ₗ[ℂ] W :=
    { toFun := fun p => ⟨x * p.val, (h p.val).mpr p.property⟩
      map_add' := by
        intro p q
        apply Subtype.ext
        exact mul_add _ _ _
      map_smul' := by
        intro c p
        apply Subtype.ext
        exact mul_smul_comm c (x) p.val }
  refine ⟨i, ?_, ?_⟩
  · intro p q hpq
    exact Subtype.ext (hx
      (congrArg Subtype.val hpq))
  · ext w
    constructor
    · rintro ⟨p, rfl⟩
      apply LinearMap.mem_ker.mpr
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mem_span_singleton.mpr ⟨p.val, rfl⟩)
    · intro hw
      have hm : w.val ∈ Ideal.span {x} :=
        Ideal.Quotient.eq_zero_iff_mem.mp (LinearMap.mem_ker.mp hw)
      obtain ⟨p, hp⟩ := Ideal.mem_span_singleton.mp hm
      have hv : p ∈ V := (h p).mp (hp ▸ w.property)
      exact ⟨⟨p, hv⟩, Subtype.ext hp.symm⟩
end Q473Plus.Cad


