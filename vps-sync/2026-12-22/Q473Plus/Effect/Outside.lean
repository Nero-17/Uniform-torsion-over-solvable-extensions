import Q473Plus.Effect.PatchException
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {X : Scheme.{0}} {K R : Type} [Field K]
  [CommRing R] [Algebra K R] {n : ℕ}
  (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j]
  (α : K) (x : Fin n → R)

theorem exception_eq_stalk_outside (p : Poly)
    (s : ∀ y : X, X.presheaf.stalk y)
    (hs : ∀ a, j.stalkMap a (s (j a)) =
      (Spec (CommRingCat.of R)).presheaf.germ ⊤ a trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (evaluateRing α (List.ofFn x) p))) :
    exceptionSet j α x p = {y : X | y ∈ j ''ᵁ ⊤ ∧ IsUnit (s y)}ᶜ := by
  unfold exceptionSet patchOpen
  congr 1
  ext y
  have test (a : Spec (CommRingCat.of R)) :
      a ∈ PrimeSpectrum.basicOpen (evaluateRing α (List.ofFn x) p) ↔ IsUnit (s (j a)) := by
    rw [← basicOpen_eq_of_affine (R := CommRingCat.of R)]
    refine (Scheme.mem_basicOpen_top (Spec (CommRingCat.of R)) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv (evaluateRing α (List.ofFn x) p)) a).trans ?_
    rw [← hs a]
    exact isUnit_map_iff (j.stalkMap a).hom _
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨⟨a,trivial,rfl⟩,(test a).mp ha⟩
  · rintro ⟨⟨a,_,rfl⟩,ha⟩
    exact ⟨a,(test a).mpr ha,rfl⟩

open scoped Classical in
noncomputable def affineRawValue (w : R) (y : X) : X.presheaf.stalk y :=
  if h : ∃ a, j a = y then
    h.choose_spec ▸ (inv (j.stalkMap h.choose))
      ((Spec (CommRingCat.of R)).presheaf.germ ⊤ h.choose trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv w))
  else 0

theorem affineRawValue_map (w : R) (a : Spec (CommRingCat.of R)) :
    j.stalkMap a (affineRawValue j w (j a)) =
      (Spec (CommRingCat.of R)).presheaf.germ ⊤ a trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv w) := by
  have h : ∃ b, j b = j a := ⟨a,rfl⟩
  unfold affineRawValue
  rw [dite_eq_left h]
  suffices aux : ∀ (b : Spec (CommRingCat.of R)) (eq : j b = j a),
      j.stalkMap a (eq ▸ (inv (j.stalkMap b)) ((Spec (CommRingCat.of R)).presheaf.germ ⊤ b trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv w))) =
      (Spec (CommRingCat.of R)).presheaf.germ ⊤ a trivial
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv w) from aux _ h.choose_spec
  intro b eq
  have eb := j.isOpenEmbedding.injective eq
  subst b
  exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (j.stalkMap a)) _

theorem exception_eq_affineRaw (p : Poly) :
    exceptionSet j α x p = {y : X | y ∈ j ''ᵁ ⊤ ∧
      IsUnit (affineRawValue j (evaluateRing α (List.ofFn x) p) y)}ᶜ :=
  exception_eq_stalk_outside j α x p _ (affineRawValue_map j _)
end Q473Plus.Effect.Payload
