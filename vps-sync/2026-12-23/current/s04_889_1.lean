import Mathlib
namespace Q473.OrderedForms889
open MvPolynomial
noncomputable section
variable {K I : Type*} [Field K]

def form (j : I) (D : ℕ) (p : MvPolynomial I K) : MvPolynomial I K :=
  ∑ n ∈ Finset.range (p.totalDegree + 1), homogeneousComponent n p * X j ^ (D - n)

theorem degree (j : I) (D : ℕ) (p : MvPolynomial I K) (hd : p.totalDegree ≤ D) :
    (form j D p).IsHomogeneous D := by
  unfold form
  apply IsHomogeneous.sum
  intro n hn
  have h : n ≤ D := (Nat.le_of_lt_succ (Finset.mem_range.mp hn)).trans hd
  have t := (homogeneousComponent_isHomogeneous n p).mul
    (isHomogeneous_X_pow (R := K) j (D - n))
  simpa only [Nat.add_sub_of_le h] using t

theorem chart (j : I) (D : ℕ) (p : MvPolynomial I K) (hd : p.totalDegree ≤ D)
    (x : I → K) (hx : x j ≠ 0) :
    eval x (form j D p) = x j ^ D * eval ((x j)⁻¹ • x) p := by
  let y := (x j)⁻¹ • x
  have hy : y j = 1 := by simp [y, hx]
  have h : eval y (form j D p) = eval y p := by
    unfold form
    rw [map_sum]
    conv_rhs => rw [← sum_homogeneousComponent p, map_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [map_mul, map_pow, eval_X, hy, one_pow, mul_one]
  have e := (degree j D p hd).eval_smul (x j) y
  rw [h, show x j • y = x from smul_inv_smul₀ hx x] at e
  exact e

variable {Y L : Type*} [TopologicalSpace Y] [Fintype I] [Fintype L]

def productValue (a : ℕ) (s : Y → K) (x : Y → I → K) (g : Y → L → K)
    (i : I) (u : Fin a → L) (y : Y) : K :=
  s y * x y i * ∏ t, g y (u t)

theorem globalForms (a b : ℕ) (s : Y → K) (x : Y → I → K) (g : Y → L → K)
    (p : I → I → (Fin a → L) → MvPolynomial I K)
    (localEq : ∀ j i u y, x y j ≠ 0 →
      eval ((x y j)⁻¹ • x y) (p j i u) = productValue a s x g i u y / x y j ^ (a*b))
    (denseChart : ∀ j, (∃ y, x y j ≠ 0) → Dense {y | x y j ≠ 0})
    (closedEq : ∀ (j i : I) (u : Fin a → L) (c : ℕ) (f : MvPolynomial I K),
      f.IsHomogeneous (a*b+c) →
      IsClosed {y | eval (x y) f = productValue a s x g i u y * x y j ^ c}) :
    ∃ c : ℕ, ∀ (j : {j : I // ∃ y, x y j ≠ 0}) (i : I) (u : Fin a → L),
      ∃ f : MvPolynomial I K, f.IsHomogeneous (a*b+c) ∧
        ∀ y, eval (x y) f = productValue a s x g i u y * x y j.val ^ c := by
  classical
  let d : I × I × (Fin a → L) → ℕ := fun t => (p t.1 t.2.1 t.2.2).totalDegree
  let c := Finset.univ.sup d
  refine ⟨c, ?_⟩
  intro j i u
  have hd : (p j.val i u).totalDegree ≤ a*b+c :=
    le_trans (show d (j.val,i,u) ≤ c from Finset.le_sup (Finset.mem_univ _))
      (Nat.le_add_left _ _)
  have hf := degree j.val (a*b+c) (p j.val i u) hd
  refine ⟨_, hf, ?_⟩
  intro y
  refine closure_minimal ?_ (closedEq j.val i u c _ hf) (denseChart j.val j.property y)
  intro z hz
  change x z j.val ≠ 0 at hz
  change eval (x z) (form _ _ _) = _
  rw [chart _ _ _ hd _ hz, localEq _ _ _ _ hz, pow_add]
  field_simp

theorem discard {x : Y → I → K} (i : I) (hi : ¬ ∃ y, x y i ≠ 0)
    (a : ℕ) (s : Y → K) (g : Y → L → K) (u : Fin a → L) (y : Y) :
    productValue a s x g i u y = 0 := by
  have h : x y i = 0 := by by_contra hn; exact hi ⟨y,hn⟩
  simp [productValue,h]
end
end Q473.OrderedForms889
