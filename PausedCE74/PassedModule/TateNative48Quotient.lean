import TateNative44Local
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473Plus.TateQuotient48

variable {G R : Type} [Group G] [CommRing R] (ρ : G →* (R ≃+* R))

def invariants : Subring R where
  carrier := {r | ∀ g : G, ρ g r = r}
  zero_mem' := fun g => map_zero (ρ g)
  one_mem' := fun g => map_one (ρ g)
  add_mem' := by intro a b ha hb g; rw [map_add, ha g, hb g]
  mul_mem' := by intro a b ha hb g; rw [map_mul, ha g, hb g]
  neg_mem' := by intro a ha g; rw [map_neg, ha g]

noncomputable def quotientArrow :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of ↥(invariants ρ)) :=
  Spec.map (CommRingCat.ofHom (invariants ρ).subtype)

theorem invariantArrow (g : G) :
    Spec.map (CommRingCat.ofHom (ρ g).toRingHom) ≫ quotientArrow ρ = quotientArrow ρ := by
  unfold quotientArrow
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom (invariants ρ).subtype ≫ CommRingCat.ofHom (ρ g).toRingHom =
      CommRingCat.ofHom (invariants ρ).subtype := by
    ext x
    exact x.property g
  rw [h]

theorem factorUnique {S : Type} [CommRing S] (f : S →+* R)
    (hf : ∀ g : G, (ρ g).toRingHom.comp f = f) :
    ∃! k : S →+* ↥(invariants ρ), (invariants ρ).subtype.comp k = f := by
  have h : ∀ s : S, f s ∈ invariants ρ := fun s g => DFunLike.congr_fun (hf g) s
  refine ⟨f.codRestrict (invariants ρ) h, ?_, ?_⟩
  · ext s; rfl
  · intro k hk
    apply RingHom.ext
    intro s
    exact Subtype.ext (DFunLike.congr_fun hk s)

theorem descendPoint {S T : Scheme} (p : S ⟶ T) [EffectiveEpi p]
    (f : S ⟶ Spec (CommRingCat.of R))
    (overlap : pullback.fst p p ≫ f ≫ quotientArrow ρ =
      pullback.snd p p ≫ f ≫ quotientArrow ρ) :
    ∃! y : T ⟶ Spec (CommRingCat.of ↥(invariants ρ)),
      p ≫ y = f ≫ quotientArrow ρ := by
  have compat : ∀ {Z : Scheme} (a b : Z ⟶ S), a ≫ p = b ≫ p →
      a ≫ f ≫ quotientArrow ρ = b ≫ f ≫ quotientArrow ρ := by
    intro Z a b h
    have eq := congrArg (fun k => pullback.lift a b h ≫ k) overlap
    simpa only [← Category.assoc, pullback.lift_fst, pullback.lift_snd] using eq
  refine ⟨EffectiveEpi.desc p (f ≫ quotientArrow ρ) compat,
    EffectiveEpi.fac p (f ≫ quotientArrow ρ) compat, ?_⟩
  intro y hy
  exact (cancel_epi p).mp (hy.trans (EffectiveEpi.fac p _ compat).symm)

end Q473Plus.TateQuotient48
