import Q473Plus.Lie.SLTwoCocycle
import Q473Plus.Lie.LeviReference
namespace Q473Plus.Lie.Grid.Model
open Triple

/-- Whitehead's second lemma for sl₂, using the ordered basis e,f,h and the
Chevalley–Eilenberg differential. E,F,H give the action of those basis vectors. -/
def WhiteheadReference : Prop :=
  ∀ (K V : Type) [Field K] [CharZero K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (E F H : Module.End K V),
    (∀ v, E (F v) - F (E v) = H v) →
    (∀ v, H (E v) - E (H v) = (2 : K) • E v) →
    (∀ v, F (H v) - H (F v) = (2 : K) • F v) →
    ∀ ω : Coords K →ₗ[K] Coords K →ₗ[K] V, (∀ x, ω x x = 0) →
      (∀ x y z, slCyclic E F H ω x y z + slCyclic E F H ω y z x +
        slCyclic E F H ω z x y = 0) →
      ∃ t : Coords K →ₗ[K] V, ∀ x y,
        slAct E F H x (t y) - slAct E F H y (t x) - t (slBracket x y) = ω x y

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] V)
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (sk : ∀ x y, B x y = -B y x)

include jac sk in
theorem differential_closed (x : Coords V) (hx : residual B x = 0) (y : Coords V) :
    linearE B x (linearD B x y) = 0 := by
  obtain ⟨ef,he,fh⟩ := exact_triple B x hx
  change B x.1 (B x.2.1 y.2.2 + B y.2.1 x.2.2 - (2 : K) • y.2.1) +
    B x.2.1 (B x.2.2 y.1 + B y.2.2 x.1 - (2 : K) • y.1) +
    B x.2.2 (B x.1 y.2.1 + B y.1 x.2.1 - y.2.2) = 0
  simp only [map_sub,map_add,map_smul]
  rw [jac x.1 x.2.1 y.2.2,jac x.2.1 x.2.2 y.1,jac x.2.2 x.1 y.2.1,
    ef,he,fh,sk y.2.1 x.2.2,sk y.2.2 x.1,sk y.1 x.2.1]
  simp only [map_neg,map_smul,LinearMap.smul_apply]
  abel

include jac sk in
set_option maxHeartbeats 1200000 in
theorem whitehead_component [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]
    (white : WhiteheadReference) (x : Coords V) (hx : residual B x = 0) :
    LinearMap.range (linearD B x) = LinearMap.ker (linearE B x) := by
  apply le_antisymm
  · rintro _ ⟨y,rfl⟩
    exact differential_closed B jac sk x hx y
  intro a ha
  obtain ⟨ef,he,fh⟩ := exact_triple B x hx
  have h1 (v : V) : B x.1 (B x.2.1 v) - B x.2.1 (B x.1 v) = B x.2.2 v := by
    rw [jac,ef,add_sub_cancel_right]
  have h2 (v : V) : B x.2.2 (B x.1 v) - B x.1 (B x.2.2 v) = (2 : K) • B x.1 v := by
    rw [jac,he,add_sub_cancel_right,map_smul,LinearMap.smul_apply]
  have h3 (v : V) : B x.2.1 (B x.2.2 v) - B x.2.2 (B x.2.1 v) = (2 : K) • B x.2.1 v := by
    rw [jac,fh,add_sub_cancel_right,map_smul,LinearMap.smul_apply]
  have alt (u : Coords K) : slTwoForm a u u = 0 := by
    change slAlt a u u = 0
    unfold slAlt
    module
  obtain ⟨t,ht⟩ := white K V (B x.1) (B x.2.1) (B x.2.2) h1 h2 h3 (slTwoForm a)
    alt (sl_cocycle _ _ _ a ha)
  let e : Coords K := (1,0,0)
  let f : Coords K := (0,1,0)
  let h : Coords K := (0,0,1)
  have fe : slBracket f h = (2 : K) • f := by simp [slBracket,f,h]
  have eh : slBracket h e = (2 : K) • e := by simp [slBracket,h,e]
  have hh : slBracket e f = h := by simp [slBracket,e,f,h]
  have a1 := ht f h
  have a2 := ht h e
  have a3 := ht e f
  rw [fe,map_smul] at a1
  rw [eh,map_smul] at a2
  rw [hh] at a3
  refine ⟨(t e,t f,t h),Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · change B x.2.1 (t h) + B (t f) x.2.2 - (2 : K) • t f = a.1
    rw [sk (t f),← sub_eq_add_neg]
    simpa [slAct,slTwoForm,slAlt,e,f,h] using a1
  · change B x.2.2 (t e) + B (t h) x.1 - (2 : K) • t e = a.2.1
    rw [sk (t h),← sub_eq_add_neg]
    simpa [slAct,slTwoForm,slAlt,e,f,h] using a2
  · change B x.1 (t f) + B (t e) x.2.1 - t h = a.2.2
    rw [sk (t e),← sub_eq_add_neg]
    simpa [slAct,slTwoForm,slAlt,e,f,h] using a3

theorem decomposition_of_references (levi : LeviReference) (white : WhiteheadReference)
    (r : ℕ) : Decomposition r := by
  intro K _ _ _ B jac sk
  exact ⟨whitehead_component B jac sk white,levi_component levi K B jac sk⟩
end Q473Plus.Lie.Grid.Model
