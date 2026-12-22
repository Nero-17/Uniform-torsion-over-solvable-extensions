import Q473Plus.Cad.RegularCover
import Q473Plus.LocalizationAction
import Q473Plus.Cad.LocalEvaluation
import Q473Plus.MarkedAffineDescent
open Q473Plus.Effect.KernelPoint Matrix CategoryTheory PrimeSpectrum
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety Q473.DepthBridge
namespace Q473Plus
open Cad
variable {G J : Type} [Group G] (R : J → Type) [∀ i, CommRing (R i)] [∀ i, Algebra ℚ (R i)]
    (σ : ∀ i, G →* (R i ≃ₐ[ℚ] R i)) (c : ∀ i, G → R i)
structure RegularRefinement where
  n : J → ℕ
  f : ∀ i, Fin (n i) → R i
  inv : ∀ i l g, σ i g (f i l) = f i l
  sub : ∀ i l, (basicOpen (f i l) : Set _) ⊆ regularOpen (c i)
  cover : ∀ i x, x ∈ regularOpen (c i) → ∃ l, x ∈ basicOpen (f i l)
theorem regular_refinement [Fintype G] [∀ i, Algebra.FiniteType ℚ (R i)]
    (coord : ∀ i u x, σ i u (c i x) = c i (x*u⁻¹)) : Nonempty (RegularRefinement R σ c) := by
  choose n f inv sub cover using fun i => regular_cover (σ i) (c i) (coord i)
  exact ⟨⟨n,f,inv,sub,cover⟩⟩
variable {R σ c}
abbrev RegularRefinement.Index (D : RegularRefinement R σ c) := Σ i, Fin (D.n i)
abbrev RegularRefinement.ring (D : RegularRefinement R σ c) (j : D.Index) := Localization.Away (D.f j.1 j.2)
noncomputable def RegularRefinement.action (D : RegularRefinement R σ c) (j : D.Index) :
    G →* (D.ring j ≃ₐ[ℚ] D.ring j) := localizationAction (σ j.1) _ (D.inv j.1 j.2)

variable {K : Type} [Field K] [NumberField K] {m : ℕ} {A : AbelianVariety K}
local notation "V₃" => (Fin (2*m) → ZMod 3)
local notation "F₃" => Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3)
local notation "T₃" => sections A 3 1 (geometricSpec K)
local notation "L" => AlgebraicClosure K
set_option maxHeartbeats 2000000 in
noncomputable def refine_marked
    {τ : ∀ i, F₃ →* (R i ≃ₐ[ℚ] R i)} {coord : ∀ i, F₃ → R i}
    (D : RegularRefinement R τ coord) (M : MarkedAffineData A R τ)
    (hw : ∀ i (a : V₃ ≃+ T₃) (w : F₃ → L) (y : R i →ₐ[ℚ] L),
      (∀ r, y r = M.eval i a w r) → ∀ t, y (coord i t) = w t) :
    MarkedAffineData A D.ring D.action where
  eval j a w := localEvaluation (D.f j.1 j.2) (M.eval j.1 a w)
  cover a w free := by
    obtain ⟨i,y,hy⟩ := M.cover a w free
    let p : PrimeSpectrum (R i) := ⟨RingHom.ker y.toRingHom,RingHom.ker_isPrime _⟩
    have hp : p ∈ regularOpen (coord i) := by
      intro g hg
      by_contra! h
      apply hg
      apply inv_eq_one.mp
      apply free
      intro t
      have e : coord i (t*g⁻¹) - coord i t ∈ RingHom.ker y.toRingHom := h t
      change y (_ - _) = 0 at e
      rwa [map_sub,hw i a w y hy,hw i a w y hy,sub_eq_zero] at e
    obtain ⟨l,hl⟩ := D.cover i p hp
    obtain ⟨z,hz,_⟩ := localization_lift y (D.f i l) ((mem_basicOpen _ _).mp hl)
    exact ⟨⟨i,l⟩,z,fun r => (localEvaluation_apply _ _ z (fun t => (hz t).trans (hy t)) r).symm⟩
  conjugate j a w s r := by
    symm
    exact localEvaluation_natural _ _ _ (.refl) (.refl) (s.restrictScalars ℚ)
      (fun _ => rfl) (fun t => (M.conjugate j.1 a w s t).symm) r
  reframe j a w u r := by
    exact localEvaluation_natural _ _ _ (τ j.1 u) (D.action j u) (.refl)
      (localizationAction_apply _ _ (D.inv j.1 j.2) u) (M.reframe j.1 a w u) r
end Q473Plus
