import Q473.PolarBridge.Primitive
import Q473.Polar.Intersection

namespace Q473.PolarBridge

open Q473.Polar

noncomputable section

variable {R A : Type*} [Ring R] [NormedRing A] [Algebra ℚ A]

abbrev ringShortPair (L : AddSubgroup A) (r : ℝ) : AddSubgroup (A × A) :=
  (L.prod L) ⊓ ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup

variable (f : R →+* A) (r : ℝ)

def fullPairEquiv (hf : Function.Injective f) :
    (R × R) ≃+ ↥(f.toAddMonoidHom.range.prod f.toAddMonoidHom.range) := by
  let g : R × R →+ ↥(f.toAddMonoidHom.range.prod f.toAddMonoidHom.range) :=
    { toFun := fun x => ⟨(f x.1, f x.2), ⟨x.1, rfl⟩, ⟨x.2, rfl⟩⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := by intro x y; apply Subtype.ext; simp }
  refine AddEquiv.ofBijective g ⟨?_, ?_⟩
  · intro x y h
    have he : (f x.1, f x.2) = (f y.1, f y.2) := congrArg Subtype.val h
    exact Prod.ext (hf (congrArg Prod.fst he)) (hf (congrArg Prod.snd he))
  · rintro ⟨⟨a, b⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩
    exact ⟨(x, y), Subtype.ext (Prod.ext hx hy)⟩

def shortPairEquiv (hf : Function.Injective f) :
    (shortLattice f r × shortLattice f r) ≃+ ↥(ringShortPair f.toAddMonoidHom.range r) := by
  let g : shortLattice f r × shortLattice f r →+ ↥(ringShortPair f.toAddMonoidHom.range r) :=
    { toFun := fun x => ⟨(f x.1, f x.2), ⟨⟨x.1, rfl⟩, ⟨x.2, rfl⟩⟩, x.1.property, x.2.property⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := by intro x y; apply Subtype.ext; simp }
  refine AddEquiv.ofBijective g ⟨?_, ?_⟩
  · intro x y h
    have he : (f x.1, f x.2) = (f y.1, f y.2) := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (hf (congrArg Prod.fst he)))
      (Subtype.ext (hf (congrArg Prod.snd he)))
  · rintro ⟨⟨a, b⟩, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩, ha, hb⟩
    change f x = a at hx
    change f y = b at hy
    subst a
    subst b
    exact ⟨(⟨x, ha⟩, ⟨y, hb⟩), rfl⟩

private theorem free_of_rational_embedding [Module.Finite ℤ R] (hf : Function.Injective f) :
    Module.Free ℤ R := by
  have ht : Module.IsTorsionFree ℤ R := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro a x h
    have hx := congrArg f h
    rw [map_zsmul, map_zero, ← Int.cast_smul_eq_zsmul ℚ] at hx
    rcases smul_eq_zero.mp hx with ha | hx
    · exact Or.inl (Int.cast_eq_zero.mp ha)
    · exact Or.inr (hf (hx.trans (map_zero f).symm))
  exact Module.free_of_finite_type_torsion_free'

def fullPairBasis [Module.Finite ℤ R] (hf : Function.Injective f) :
    ↥(f.toAddMonoidHom.range.prod f.toAddMonoidHom.range) ≃+
      (Fin (Module.finrank ℤ (R × R)) → ℤ) := by
  have hfree := free_of_rational_embedding f hf
  exact (fullPairEquiv f hf).symm.trans (Module.finBasis ℤ (R × R)).equivFun.toAddEquiv

def shortPairBasis [Module.Finite ℤ R] (hf : Function.Injective f) {i : ℕ}
    (hi : Module.finrank ℚ (shortSpan f.toAddMonoidHom.range r) = i) :
    ↥(ringShortPair f.toAddMonoidHom.range r) ≃+ (Fin (2 * i) → ℤ) := by
  have hfree := free_of_rational_embedding f hf
  have hdim : Module.finrank ℤ (shortLattice f r × shortLattice f r) = 2 * i := by
    rw [Module.finrank_prod, shortLattice_finrank f r hf, hi, two_mul]
  exact (shortPairEquiv f r hf).symm.trans
    (Module.finBasisOfFinrankEq ℤ _ hdim).equivFun.toAddEquiv

variable [Star R]

def ringShear (z : R) : (A × A) →+ (A × A) where
  toFun x := (f z * x.2, -f (star z) * x.1)
  map_zero' := by simp
  map_add' := by intro x y; simp [mul_add]

omit [Algebra ℚ A] in
theorem ringShear_mem (z : R) :
    ∀ x ∈ f.toAddMonoidHom.range.prod f.toAddMonoidHom.range,
      ringShear f z x ∈ f.toAddMonoidHom.range.prod f.toAddMonoidHom.range := by
  rintro ⟨a, b⟩ ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  change f x = a at hx
  change f y = b at hy
  subst a
  subst b
  exact ⟨⟨z * y, map_mul f z y⟩, ⟨-star z * x, by
    change f (-star z * x) = -f (star z) * f x
    rw [map_mul, map_neg]⟩⟩

theorem primitive_restriction [Module.Finite ℤ R] (hf : Function.Injective f)
    (hspan : Submodule.span ℚ (Set.range f) = ⊤)
    (hproper : shortSpan f.toAddMonoidHom.range r ≠ ⊤)
    (hone : (1 : A) ∈ shortSpan f.toAddMonoidHom.range r) :
    ∃ (z : R)
      (π : ↥(f.toAddMonoidHom.range.prod f.toAddMonoidHom.range) →+
        ↥(ringShortPair f.toAddMonoidHom.range r))
      (φ : ↥(f.toAddMonoidHom.range.prod f.toAddMonoidHom.range) →+ ℤ)
      (x₀ : ↥(ringShortPair f.toAddMonoidHom.range r)),
      (∀ y, π (polarInclusion _ ((shortSpan f.toAddMonoidHom.range r).prod
        (shortSpan f.toAddMonoidHom.range r)) y) = y) ∧
      (∀ y, φ (polarInclusion _ ((shortSpan f.toAddMonoidHom.range r).prod
        (shortSpan f.toAddMonoidHom.range r)) y) = 0) ∧
      φ (polarRestriction (ringShear f z) _ ((shortSpan f.toAddMonoidHom.range r).prod
        (shortSpan f.toAddMonoidHom.range r)) (ringShear_mem f z) x₀) = -1 := by
  obtain ⟨z, π, φ, x₀, hπ, hφ, hx⟩ := primitive_pair f r hspan hproper hone
  let small := shortPairEquiv f r hf
  let large := fullPairEquiv f hf
  let L := f.toAddMonoidHom.range
  let S := (shortSpan L r).prod (shortSpan L r)
  have hj (x : shortLattice f r × shortLattice f r) :
      polarInclusion (L.prod L) S (small x) = large (pairIncl (shortLattice f r) x) := rfl
  have hZ (x : shortLattice f r × shortLattice f r) :
      polarRestriction (ringShear f z) (L.prod L) S (ringShear_mem f z) (small x) =
        large (pairShear (shortLattice f r) z (star z) x) := by
    apply Subtype.ext
    change (f z * f x.2, -f (star z) * f x.1) =
      (f (z * (x.2 : R)), f (-star z * (x.1 : R)))
    rw [map_mul, map_mul, map_neg]
  refine ⟨z, small.toAddMonoidHom.comp (π.comp large.symm.toAddMonoidHom),
    φ.comp large.symm.toAddMonoidHom, small x₀, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := small.surjective y
    change small (π (large.symm (polarInclusion (L.prod L) S (small x)))) = small x
    rw [hj, AddEquiv.symm_apply_apply, hπ]
  · intro y
    obtain ⟨x, rfl⟩ := small.surjective y
    change φ (large.symm (polarInclusion (L.prod L) S (small x))) = 0
    rw [hj, AddEquiv.symm_apply_apply, hφ]
  · change φ (large.symm
      (polarRestriction (ringShear f z) (L.prod L) S (ringShear_mem f z) (small x₀))) = -1
    rw [hZ, AddEquiv.symm_apply_apply, hx]

end

end Q473.PolarBridge
