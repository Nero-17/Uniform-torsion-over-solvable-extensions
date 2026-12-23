import Mathlib
open AlgebraicGeometry CategoryTheory Set
namespace Q473.CE74.FiniteAtlas1152
universe u
variable {X Y : Scheme.{u}}

theorem finite_neighborhoods {ι : Type*} [Finite ι] (atlas : ι → X.Opens)
    (aff : ∀ i, IsAffineOpen (atlas i)) (cover : ∀ x : X, ∃ i, x ∈ atlas i)
    (P : X.Opens → Prop) :
    (∀ x : X, ∃ V : X.Opens, x ∈ V ∧ P V) ↔
      ∃ s : Finset X.Opens, (∀ V ∈ s, P V) ∧ ∀ x : X, ∃ V ∈ s, x ∈ V := by
  classical
  constructor
  · intro h
    choose V hv hp using h
    have hc : IsCompact (Set.univ : Set X) := by
      rw [show (Set.univ : Set X) = ⋃ i, (atlas i : Set X) from
        Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr (cover x)) |>.symm]
      exact isCompact_iUnion (fun i => (aff i).isCompact)
    obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun x => (V x : Set X))
      (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hv x⟩)
    refine ⟨t.image V, ?_, ?_⟩
    · intro W hw
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw
      exact hp x
    · intro x
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
      obtain ⟨hyt, hxy⟩ := Set.mem_iUnion.mp hy
      exact ⟨V y, Finset.mem_image_of_mem V hyt, hxy⟩
  · rintro ⟨s, hs, hc⟩ x
    obtain ⟨V, hV, hx⟩ := hc x
    exact ⟨V, hx, hs V hV⟩

def good (f : X ⟶ Y) (d : Option ℕ) (V : X.Opens) : Prop :=
  ∃ U : Y.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧
    ∃ e : V ≤ f ⁻¹ᵁ U, match d with
    | none => (f.appLE U V e).hom.IsStandardSmooth
    | some n => RingHom.IsStandardSmoothOfRelativeDimension n (f.appLE U V e).hom

def smoothTest {X Y : Scheme.{u}} (f : X ⟶ Y) (d : Option ℕ) : Prop :=
  ∃ s : Finset X.Opens, (∀ V ∈ s, good f d V) ∧ ∀ x : X, ∃ V ∈ s, x ∈ V

theorem smoothTest_iff {ι : Type*} [Finite ι] (atlas : ι → X.Opens)
    (aff : ∀ i, IsAffineOpen (atlas i)) (cover : ∀ x : X, ∃ i, x ∈ atlas i)
    (f : X ⟶ Y) (d : Option ℕ) :
    smoothTest f d ↔ match d with
      | none => Smooth f
      | some n => SmoothOfRelativeDimension n f := by
  unfold smoothTest
  rw [← finite_neighborhoods atlas aff cover]
  cases d with
  | none =>
    rw [Smooth.iff_forall_exists_isStandardSmooth]
    unfold good
    exact forall_congr' fun x => ⟨fun ⟨V,hx,U,hu,hv,e,h⟩ => ⟨U,hu,V,hv,hx,e,h⟩,
      fun ⟨U,hu,V,hv,hx,e,h⟩ => ⟨V,hx,U,hu,hv,e,h⟩⟩
  | some n =>
    change (∀ x : X, ∃ V : X.Opens, x ∈ V ∧ good f (some n) V) ↔ SmoothOfRelativeDimension n f
    rw [smoothOfRelativeDimension_iff]
    unfold good
    exact forall_congr' fun x => ⟨fun ⟨V,hx,U,hu,hv,e,h⟩ => ⟨U,hu,V,hv,hx,e,h⟩,
      fun ⟨U,hu,V,hv,hx,e,h⟩ => ⟨V,hx,U,hu,hv,e,h⟩⟩

theorem containment {ι : Type*} [Finite ι] {R : ι → Type*} [∀ i, CommRing (R i)]
    (equations : ∀ i, Finset (R i)) (graph : ∀ i, Ideal (R i)) :
    (∀ i, ∀ r ∈ equations i, r ∈ graph i) ↔
      ∀ i, Ideal.span (equations i : Set (R i)) ≤ graph i := by
  exact forall_congr' fun i => ⟨fun h => Ideal.span_le.mpr (fun _ hr => h _ hr),
    fun h _ hr => h (Ideal.subset_span hr)⟩

theorem nondegenerate {K E ι : Type*} [Field K] [AddCommGroup E] [Module K E]
    [Finite ι] {R : ι → Type*} [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
    (I : ∀ i, Ideal (R i)) (forms : ∀ i, E →ₗ[K] R i) :
    (⨅ i, LinearMap.ker ((Ideal.Quotient.mkₐ K (I i)).toLinearMap.comp (forms i))) = ⊥ ↔
      ∀ l : E, (∀ i, forms i l ∈ I i) → l = 0 := by
  rw [eq_bot_iff]
  simp only [SetLike.le_def, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_bot]

theorem projection {ι κ G P : Type*} [Finite ι] [Finite κ]
    (A : ι → Set G) (B : κ → Set P)
    (ca : ∀ x, ∃ i, x ∈ A i) (cb : ∀ y, ∃ j, y ∈ B j) (p : G → P) :
    ((∀ j, ∀ y ∈ B j, ∃ i, ∃ x ∈ A i, p x = y) ∧
      (∀ i k, ∀ x ∈ A i, ∀ z ∈ A k, p x = p z → x = z)) ↔
      Function.Bijective p := by
  constructor
  · rintro ⟨onto, diagonal⟩
    constructor
    · intro x z h
      obtain ⟨i, hi⟩ := ca x
      obtain ⟨k, hk⟩ := ca z
      exact diagonal i k x hi z hk h
    · intro y
      obtain ⟨j, hj⟩ := cb y
      obtain ⟨_, x, _, hx⟩ := onto j y hj
      exact ⟨x, hx⟩
  · rintro ⟨inj, surj⟩
    refine ⟨?_, fun _ _ _ _ _ _ h => inj h⟩
    intro _ y _
    obtain ⟨x, hx⟩ := surj y
    obtain ⟨i, hi⟩ := ca x
    exact ⟨i, x, hi, hx⟩

end Q473.CE74.FiniteAtlas1152
