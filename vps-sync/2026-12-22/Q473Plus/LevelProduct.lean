import Q473Plus.RegularRefinement
import Q473Plus.Cad.PolynomialValue
import Q473Plus.PolynomialAction
open Q473Plus.Effect.KernelPoint Matrix CategoryTheory
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety Q473.DepthBridge
namespace Q473Plus
open Cad MvPolynomial
variable {K : Type} [Field K] [NumberField K] {m : ℕ} (A : AbelianVariety K)
local notation "V₃" => (Fin (2*m) → ZMod 3)
local notation "F₃" => Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3)
local notation "T₃" => sections A 3 1 (geometricSpec K)
local notation "L" => AlgebraicClosure K
variable {J : Type} (R : J → Type) [∀ i, CommRing (R i)] [∀ i, Algebra ℚ (R i)]
    (σ : ∀ i, Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3) →* (R i ≃ₐ[ℚ] R i))

structure LevelData where
  eval : ∀ i, (V₃ → T₃) → R i → L
  cover : ∀ a : V₃ ≃+ T₃, ∃ (i : J) (y : R i →ₐ[ℚ] L), ∀ r, y r = eval i a r
  conjugate : ∀ (i : J) (a : V₃ ≃+ T₃) (s : L ≃ₐ[K] L) r,
    s (eval i a r) = eval i (fun z => specAction s ≫
      (show geometricSpec K ⟶ torsionScheme A 3 1 from a z)) r
  reframe : ∀ (i : J) (a : V₃ ≃+ T₃) (u : F₃) r,
    eval i (fun z => a (u.val *ᵥ z)) r = eval i a (σ i u r)
variable {A R σ}

noncomputable def LevelData.product (M : LevelData A R σ) :
    MarkedAffineData A (fun i => MvPolynomial F₃ (R i)) (fun i => polynomialAction (σ i)) where
  eval i a w := polynomialValue (M.eval i a) w
  cover a w _ := by
    obtain ⟨i,y,hy⟩ := M.cover a
    obtain ⟨z,hz,_⟩ := polynomialValue_algHom y w
    exact ⟨i,z,fun r => by rw [← hz,funext hy]⟩
  conjugate i a w s r := by
    symm
    exact polynomialValue_transport (a := M.eval i a) (w := w) (s.restrictScalars ℚ)
      (.refl) 1 (.refl) (fun t => (M.conjugate i a s t).symm)
      (fun t => by rw [inv_one,mul_one]; rfl) (fun t => by rw [inv_one,mul_one]; rfl) (fun _ => rfl) r
  reframe i a w u r := by
    exact polynomialValue_transport (a := M.eval i a) (w := w) (.refl) (σ i u) u
      (polynomialAction (σ i) u) (M.reframe i a u) (fun _ => rfl)
      (polynomialAction_X _ _) (polynomialAction_C _ _) r

set_option maxHeartbeats 1500000 in
noncomputable def LevelData.freeProduct (M : LevelData A R σ)
    (D : RegularRefinement (fun i => MvPolynomial F₃ (R i)) (fun i => polynomialAction (σ i))
      (fun _ => X)) : MarkedAffineData A D.ring D.action := by
  apply refine_marked D M.product
  intro i a w y hy t
  change ∀ r, y r = polynomialValue (M.eval i a) w r at hy
  by_cases h : ∃ f : R i →ₐ[ℚ] L, ∀ z, M.eval i a z = f z
  · rw [hy,polynomialValue,dite_eq_left h]
    simp
  have e := hy 1
  rw [map_one,polynomialValue,dite_eq_right h] at e
  exact (one_ne_zero e).elim
end Q473Plus
