import Q473.PolarBridge.BettiComparison

/-! Restrict the two Betti realizations to a star-stable suborder.
The rational algebra is the span of the smaller order in the original
rational algebra. The integral basis and the real change of basis are unchanged. -/

noncomputable section
namespace Q473.PolarBridge.BettiComparison

open scoped Pointwise

variable {S A : Type} [Ring S] [Ring A]

section Span

variable {B : Type} [Ring B] [Algebra ℚ B] (g : S →+* B)

private def imageAlgebra : Subalgebra ℚ B where
  carrier := (Submodule.span ℚ (Set.range g) : Set B)
  add_mem' := fun hx hy => (Submodule.span ℚ (Set.range g)).add_mem hx hy
  mul_mem' := by
    intro x y hx hy
    have hmul : Submodule.span ℚ (Set.range g) * Submodule.span ℚ (Set.range g) ≤
        Submodule.span ℚ (Set.range g) := by
      rw [Submodule.span_mul_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨a * b, map_mul g a b⟩
    exact hmul (Submodule.mul_mem_mul hx hy)
  algebraMap_mem' := by
    intro q
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Submodule.span ℚ (Set.range g)).smul_mem q (Submodule.subset_span ⟨1, map_one g⟩)

private def imageHom : S →+* ↥(imageAlgebra g) where
  toFun x := ⟨g x, show g x ∈ Submodule.span ℚ (Set.range g) from
    Submodule.subset_span ⟨x, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero g)
  map_one' := Subtype.ext (map_one g)
  map_add' x y := Subtype.ext (map_add g x y)
  map_mul' x y := Subtype.ext (map_mul g x y)

private theorem imageHom_span : Submodule.span ℚ (Set.range (imageHom g)) = ⊤ := by
  apply top_unique
  intro x _
  have hx : x.val ∈ Submodule.span ℚ (Set.range g) := x.property
  refine Submodule.span_induction
    (p := fun y hy => (⟨y, hy⟩ : ↥(imageAlgebra g)) ∈
      Submodule.span ℚ (Set.range (imageHom g))) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, rfl⟩
    exact Submodule.subset_span ⟨s, rfl⟩
  · exact (Submodule.span ℚ (Set.range (imageHom g))).zero_mem
  · intro a b ha hb ia ib
    exact (Submodule.span ℚ (Set.range (imageHom g))).add_mem ia ib
  · intro q a ha ia
    exact (Submodule.span ℚ (Set.range (imageHom g))).smul_mem q ia

variable [StarRing B] [StarRing S]

private theorem image_star_mem (hg : ∀ x, g (star x) = star (g x))
    (x : ↥(imageAlgebra g)) : star x.val ∈ imageAlgebra g := by
  let L := (starAddEquiv : B ≃+ B).toAddMonoidHom.toRatLinearMap
  have h : Submodule.span ℚ (Set.range g) ≤
      (Submodule.span ℚ (Set.range g)).comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    change star (g a) ∈ Submodule.span ℚ (Set.range g)
    exact Submodule.subset_span ⟨star a, hg a⟩
  exact h (show x.val ∈ Submodule.span ℚ (Set.range g) from x.property)

@[instance_reducible] private def imageStarRing (hg : ∀ x, g (star x) = star (g x)) :
    StarRing ↥(imageAlgebra g) where
  star x := ⟨star x.val, image_star_mem g hg x⟩
  star_involutive x := Subtype.ext (star_star x.val)
  star_mul x y := Subtype.ext (star_mul x.val y.val)
  star_add x y := Subtype.ext (star_add x.val y.val)

end Span

variable [StarRing S] [StarRing A] {N : ℕ}
    (D : BettiComparison A N) (f : S →+* A) (hf : Function.Injective f)
    (hstar : ∀ x, f (star x) = star (f x))

/-- Restrict along a faithful homomorphism compatible with the involution. -/
def restrict (D : BettiComparison A N) (f : S →+* A) (hf : Function.Injective f)
    (hstar : ∀ x, f (star x) = star (f x)) : BettiComparison S N := by
  letI := D.ring
  letI := D.starA
  letI := D.alg
  let g := D.f.comp f
  have hg (x : S) : g (star x) = star (g x) :=
    (congrArg D.f (hstar x)).trans (D.hstar (f x))
  letI := imageStarRing g hg
  exact {
    A := ↥(imageAlgebra g)
    f := imageHom g
    hinj := fun _ _ h => hf (D.hinj (congrArg Subtype.val h))
    hstar := fun x => Subtype.ext (hg x)
    hspan := imageHom_span g
    rat := D.rat.comp (imageAlgebra g).val.toRingHom
    faithful := fun _ _ h => Subtype.ext (D.faithful h)
    lattice := fun x => D.lattice (f x)
    ρ := D.ρ.comp (imageAlgebra g).val.toRingHom
    hρ := fun x => D.hρ x.val
    B := D.B
    C := D.C
    inverse := D.inverse
    conjugate := fun x => D.conjugate x.val
  }

theorem restrict_realAction :
    (D.restrict f hf hstar).realAction = D.realAction.comp f := rfl

end Q473.PolarBridge.BettiComparison
