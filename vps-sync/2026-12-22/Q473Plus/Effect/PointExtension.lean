import Q473Plus.Effect.CommonPortal
namespace Q473Plus.Effect
variable {K S L : Type} [Field K] [Field S] [Algebra K S] [Field L] [Algebra K L]

def openRing (B : Subalgebra K S) (u : B) :=
  Algebra.adjoin K (insert (u.val)⁻¹ (B : Set S))

theorem open_le (B : Subalgebra K S) (u : B) : B ≤ openRing B u :=
  fun _ hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)

theorem point_extension (B : Subalgebra K S) (u : B) (v : B →ₐ[K] L) (hv : v u ≠ 0) :
    ∃ w : openRing B u →ₐ[K] L, ∀ x : B, w (Subalgebra.inclusion (open_le B u) x) = v x := by
  let R := openRing B u
  let i : B →ₐ[K] R := Subalgebra.inclusion (open_le B u)
  letI : Algebra B R := i.toAlgebra
  haveI : IsScalarTower K B R := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  have hn : (u : S) ≠ 0 := by
    intro bad
    exact hv (by rw [show u = 0 from Subtype.ext bad,map_zero])
  haveI : IsLocalization.Away u R := by
    refine IsLocalization.Away.mk u ?_ ?_ ?_
    · refine IsUnit.of_mul_eq_one
        (⟨(u.val)⁻¹,Algebra.subset_adjoin (Set.mem_insert _ _)⟩ : R) ?_
      exact Subtype.ext (mul_inv_cancel₀ hn)
    · intro s
      obtain ⟨n,hn'⟩ := (clear_principal B _ u.property hn s.val s.property).exists
      refine ⟨n,⟨_,hn'⟩,?_⟩
      apply Subtype.ext
      simp only [Subalgebra.coe_mul,Subalgebra.coe_pow]
      rfl
    · intro a b e
      have eq : a = b := Subtype.ext (congrArg (fun z : R => z.val) e)
      exact ⟨0,by rw [eq]⟩
  refine ⟨IsLocalization.Away.liftAlgHom u (f := v) (isUnit_iff_ne_zero.mpr hv),?_⟩
  intro x
  exact IsLocalization.Away.lift_eq u (g := v.toRingHom) (S := R)
    (isUnit_iff_ne_zero.mpr hv) x
end Q473Plus.Effect
