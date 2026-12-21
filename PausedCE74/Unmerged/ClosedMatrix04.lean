import ClosedExtension2108

namespace Q473Plus.Lie.Grid
open Greenberg Q473Plus.Effect.Atlas MvPolynomial

theorem closed_matrix_2108
    {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]
    (F : List (Formula ℤ σ)) (q : Formula ℤ σ) (f : MvPolynomial σ ℤ)
    {p : ℕ} [Fact p.Prime] (x : σ → ℤ_[p]) {c t : ℕ} (hc : 0 < c)
    (hx : ∀ a ∈ F, valueAt x a = 0)
    (hq : (p : ℤ_[p])^(20 * greenbergPrecision (q :: F) * c * (t+1)) ∣ valueAt x q)
    (hf : ¬ (p : ℤ_[p])^(t+1) ∣ intEval x f)
    {W : Type*} {ι κ : Type} (R : W → Type) [∀ w, CommRing (R w)]
    (φ : ∀ w, ℤ_[p] →+* R w)
    (M : ∀ w, ℕ → Matrix ι κ (MvPolynomial σ (R w)))
    (bounds : W → ℕ → Prop)
    (child : ∀ y : σ → ℤ_[p], valueAt y q = 0 → (∀ a ∈ F, valueAt y a = 0) →
      (¬ (p : ℤ_[p])^(t+1) ∣ intEval y f) →
      ∃ w s, s ≤ c*(t+1) ∧ bounds w s ∧
        ∀ i j, (p : R w)^(10*s + 2*s) ∣ eval (φ w ∘ y) (M w s i j)) :
    ∃ w s, s ≤ c*(t+1) ∧ bounds w s ∧
      ∃ D : Matrix ι κ (R w),
        (∀ i j, eval (φ w ∘ x) (M w s i j) = (p : R w)^(2*s) * D i j) ∧
        (∀ i j, (p : R w)^(10*s) ∣ D i j) ∧
        ∀ (S : Type) [CommRing S] (π : R w →+* S), (p : S)^(10*s) = 0 →
          ∀ i j, π (D i j) = 0 := by
  classical
  obtain ⟨w, s, hs, hb, he⟩ := closed_extension_2108 F q f x hc hx hq hf R φ
    (fun w s (ij : ι × κ) => M w s ij.1 ij.2) bounds (by
      intro y hq' hy hf'
      obtain ⟨w, s, hs, hb, hm⟩ := child y hq' hy hf'
      exact ⟨w, s, hs, hb, fun ij => hm ij.1 ij.2⟩)
  have fac : ∀ i j, ∃ z : R w, eval (φ w ∘ x) (M w s i j) =
      (p : R w)^(10*s + 2*s) * z := fun i j => he (i,j)
  choose z hz using fac
  let D : Matrix ι κ (R w) := Matrix.of fun i j => (p : R w)^(10*s) * z i j
  refine ⟨w, s, hs, hb, D, ?_, ?_, ?_⟩
  · intro i j
    rw [hz i j, pow_add]
    change _ = (p : R w)^(2*s) * ((p : R w)^(10*s) * z i j)
    ring
  · exact fun i j => ⟨z i j, rfl⟩
  · intro S inst π hπ i j
    change π ((p : R w)^(10*s) * z i j) = 0
    rw [map_mul, map_pow, map_natCast, hπ, zero_mul]

end Q473Plus.Lie.Grid
