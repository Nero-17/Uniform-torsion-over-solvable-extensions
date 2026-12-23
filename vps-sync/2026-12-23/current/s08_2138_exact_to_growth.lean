import s08_2138_matrix
import s08_2138_extended
import s08_2138_conditional

namespace Q473.ExactGrowth2138

open LieAlgebra.SpecialLinear Q473.CE74.Matrix2138 Q473.Extended2138

variable {R O M K Γ : Type*} [CommRing R] [CommRing O] [Algebra R O]
    [LieRing M] [LieAlgebra O M] [Module R M] [IsScalarTower R O M]
    [Field K] [Algebra O K] [LinearOrder Γ]

/-- Descend a low value without requiring the functional to be integral. -/
theorem low_value (L : Submodule R M) (φ : M →ₗ[O] K) (w : K → Γ)
    (ultra : ∀ x y, min (w x) (w y) ≤ w (x + y))
    (integral : ∀ (a : O) (z : K), w z ≤ w (a • z))
    (b : Γ) (z : M) (hz : z ∈ Submodule.span O (L : Set M))
    (hb : w (φ z) ≤ b) : ∃ y ∈ L, w (φ y) ≤ b := by
  by_contra! h
  apply (not_lt_of_ge hb)
  refine Submodule.span_induction (p := fun x _ => b < w (φ x)) ?_ ?_ ?_ ?_ hz
  · exact fun x hx => h x hx
  · exact h 0 L.zero_mem
  · intro x y _ _ hx hy
    rw [map_add]
    exact lt_of_lt_of_le (lt_min hx hy) (ultra _ _)
  · intro a x _ hx
    rw [map_smul]
    exact lt_of_lt_of_le hx (integral a _)

def linearBracket (A N : Type*) [CommRing A] [LieRing N] [LieAlgebra A N] :
    N →ₗ[A] N →ₗ[A] N where
  toFun x :=
    { toFun := fun y => ⁅x, y⁆
      map_add' := lie_add x
      map_smul' := fun a => lie_smul a x }
  map_add' x y := by ext z; apply add_lie
  map_smul' a x := by ext z; apply smul_lie

set_option maxHeartbeats 800000 in
theorem exact_to_growth (L : Submodule R M)
    (u : sl (Fin 2) O →ₗ⁅O⁆ M) (φ : M →ₗ[O] K)
    (w : K → Γ) (v : ℕ → Γ) (hv : Monotone v)
    (ultra : ∀ x y, min (w x) (w y) ≤ w (x + y))
    (integral : ∀ (a : O) (z : K), w z ≤ w (a • z))
    (p d : O) (hp : p = 2 * d)
    (shift : ∀ (z : K) (n : ℕ), w z ≤ v n → w (p • z) ≤ v (n+1))
    (s c t : ℕ) (hs : s ≤ c * (t+1))
    (e0 : p^s • u (E O) ∈ Submodule.span O (L : Set M))
    (f0 : p^s • u (F O) ∈ Submodule.span O (L : Set M))
    (h0 : p^s • u (H O) ∈ Submodule.span O (L : Set M))
    (small : w (φ (u (E O))) ≤ v s ∨ w (φ (u (F O))) ≤ v s ∨
      w (φ (u (H O))) ≤ v s) (h : ℕ) :
    ∃ x ∈ layer (linearBracket O M) L h,
      w (φ x) ≤ v ((2*c+1) * 2^h * (t+1)) := by
  let br : M →ₗ[O] M →ₗ[O] M := (linearBracket O M)
  let D := fun i => Submodule.span O (layer br L i : Set M)
  let bound := fun i n => ∃ x ∈ layer br L i, w (φ x) ≤ v n
  have descend : ∀ (i j : ℕ) (x : M), p^j • x ∈ D i → w (φ x) ≤ v s →
      bound i (j+s) := by
    intro i j x hx hsmall
    apply low_value (layer br L i) φ w ultra integral _ (p^j • x) hx
    rw [map_smul]
    clear hx
    induction j with
    | zero => simpa using hsmall
    | succ j ih =>
      rw [pow_succ', mul_smul, Nat.succ_add]
      exact shift _ _ ih
  have mono : ∀ i m n, m ≤ n → bound i m → bound i n := by
    rintro i m n hmn ⟨x, hx, bx⟩
    exact ⟨x, hx, bx.trans (hv hmn)⟩
  obtain ⟨he, hf, hh⟩ := images O u
  exact (Q473.S08_2138.conditional D br (closed br L) p d
    ((mul_comm d 2).trans hp.symm) (u (E O)) (u (F O)) (u (H O))
    he hf hh s c t hs e0 f0 h0 (fun x => w (φ x) ≤ v s) small bound
    descend mono h).2

end Q473.ExactGrowth2138
