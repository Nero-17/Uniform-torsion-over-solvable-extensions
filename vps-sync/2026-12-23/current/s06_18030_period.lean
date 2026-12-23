import Mathlib

namespace Q473.Period18030

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  (L : AddSubgroup V) (M : AddSubgroup W) (A : V ≃+ W)
  (h : L.map A.toAddMonoidHom ≤ M)

def induced (hl : L.map A.toAddMonoidHom ≤ M) : V ⧸ L →+ W ⧸ M :=
  QuotientAddGroup.map L M A.toAddMonoidHom
    (fun x hx => hl ⟨x, hx, rfl⟩)

include h in
noncomputable def kernelEquiv :
    (induced L M A h).ker ≃+ (M ⧸ (L.map A.toAddMonoidHom).comap M.subtype) := by
  let f : M →+ (induced L M A h).ker :=
    (((QuotientAddGroup.mk' L).comp A.symm.toAddMonoidHom).comp M.subtype).codRestrict
      _ (by
        intro m
        change (QuotientAddGroup.mk' M) (A (A.symm (m : W))) = 0
        rw [A.apply_symm_apply]
        exact (QuotientAddGroup.eq_zero_iff _).mpr m.property)
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective L z.val
    have hz := z.property
    rw [← hx] at hz
    change (QuotientAddGroup.mk' M) (A x) = 0 at hz
    refine ⟨⟨A x, (QuotientAddGroup.eq_zero_iff _).mp hz⟩, Subtype.ext ?_⟩
    change (QuotientAddGroup.mk' L) (A.symm (A x)) = z.val
    rwa [A.symm_apply_apply]
  have hk : f.ker = (L.map A.toAddMonoidHom).comap M.subtype := by
    ext m
    change f m = 0 ↔ (m : W) ∈ L.map A.toAddMonoidHom
    rw [Subtype.ext_iff]
    change (↑(A.symm (m : W)) : V ⧸ L) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · exact fun hm => ⟨A.symm m, hm, A.apply_symm_apply m⟩
    · rintro ⟨x, hx, he⟩
      change A x = (m : W) at he
      rwa [← he, A.symm_apply_apply]
  rw [← hk]
  exact (QuotientAddGroup.quotientKerEquivOfSurjective f hs).symm

theorem kernel_card :
    Nat.card (induced L M A h).ker = ((L.map A.toAddMonoidHom).comap M.subtype).index :=
  Nat.card_congr (kernelEquiv L M A h).toEquiv

end Q473.Period18030
