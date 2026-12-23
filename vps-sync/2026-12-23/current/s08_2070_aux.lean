import Mathlib

namespace Q473.Fixed2070

inductive Word (ι : Type) : ℕ → Type
  | leaf (i : ι) : Word ι 0
  | pair {n : ℕ} (a b : Word ι n) : Word ι (n+1)

variable {K V ι : Type} [Field K] [AddCommGroup V] [Module K V]
  [Fintype ι] (b : Module.Basis ι K V) (B : V →ₗ[K] V →ₗ[K] V)

noncomputable def constants (i j k : ι) := b.repr (B (b i) (b j)) k

noncomputable def actual : {n : ℕ} → Word ι n → V
  | _, .leaf i => b i
  | _, .pair x y => B (actual x) (actual y)

noncomputable def coords [DecidableEq ι] (C : ι → ι → ι → K) :
    {n : ℕ} → Word ι n → ι → K
  | _, .leaf i => fun k => if i = k then 1 else 0
  | _, .pair x y => fun k =>
      ∑ i, ∑ j, coords C x i * (coords C y j * C i j k)

theorem expand (x y : V) (k : ι) :
    b.repr (B x y) k =
      ∑ i, ∑ j, b.repr x i * (b.repr y j * constants b B i j k) := by
  calc
    _ = b.repr (B (∑ i, b.repr x i • b i) (∑ j, b.repr y j • b j)) k := by
      rw [b.sum_repr, b.sum_repr]
    _ = _ := by
      change b.coord k (B (∑ i, b.repr x i • b i) (∑ j, b.repr y j • b j)) =
        ∑ i, ∑ j, b.repr x i * (b.repr y j * b.coord k (B (b i) (b j)))
      simp only [map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      exact mul_left_comm _ _ _

variable [DecidableEq ι]

theorem coordinates {n : ℕ} (w : Word ι n) (k : ι) :
    b.repr (actual b B w) k = coords (constants b B) w k := by
  induction w generalizing k with
  | leaf i => simp [actual, coords, Finsupp.single_apply]
  | pair x y hx hy =>
    simp only [actual, coords, expand b B (actual b B x) (actual b B y), hx, hy]

noncomputable def entry {n : ℕ} (w : Word ι n)
    (C : ι → ι → ι → K) (L : ι → K) := ∑ i, coords C w i * L i

theorem entry_eq (l : V →ₗ[K] K) {n : ℕ} (w : Word ι n) :
    entry w (constants b B) (fun i => l (b i)) = l (actual b B w) := by
  unfold entry
  calc
    _ = l (∑ i, b.repr (actual b B w) i • b i) := by
      simp only [map_sum, map_smul, smul_eq_mul, coordinates b B]
    _ = _ := by rw [b.sum_repr]

theorem branch (l : V →ₗ[K] K) {n : ℕ} (w : Word ι n)
    (v : K → WithTop ℤ) (vz : v 0 = ⊤) (t : ℤ)
    (hv : v (l (actual b B w)) ≤ t)
    (p q : (ι → ι → ι → K) → (ι → K) → K)
    (h : p (constants b B) (fun i => l (b i)) *
      q (constants b B) (fun i => l (b i)) = 0) :
    let C := constants b B
    let L := fun i => l (b i)
    (p C L = 0 ∨ q C L = 0) ∧ v (entry w C L) ≤ t ∧ entry w C L ≠ 0 := by
  dsimp only
  rw [entry_eq]
  refine ⟨mul_eq_zero.mp h, hv, ?_⟩
  intro hz
  rw [hz, vz] at hv
  exact (WithTop.coe_lt_top t).not_ge hv

end Q473.Fixed2070
