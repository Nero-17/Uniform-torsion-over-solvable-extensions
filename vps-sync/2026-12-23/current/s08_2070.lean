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

namespace Q473Plus.Exact.Split2070

variable {R K : Type*} [CommRing R] [Field K]

theorem noInput (I : Ideal R) (x : R →+* K) (hx : ∀ g ∈ I, x g = 0)
    (f : R) (hf : f ∈ I) (v : K → WithTop ℕ) (hv : v 0 = ⊤) (t : ℕ) :
    ¬ v (x f) ≤ (t : WithTop ℕ) := by
  rw [hx f hf, hv]
  simp

theorem split (I : Ideal R) (a b f : R) (hab : a * b ∈ I)
    (x : R →+* K) (hx : ∀ g ∈ I, x g = 0)
    (v : K → WithTop ℕ) (t ca cb : ℕ) (hf : v (x f) ≤ (t : WithTop ℕ))
    (witness : ℕ → Prop)
    (left : x a = 0 → v (x f) ≤ (t : WithTop ℕ) →
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ ca * (t + 1) ∧ witness s)
    (right : x b = 0 → v (x f) ≤ (t : WithTop ℕ) →
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ cb * (t + 1) ∧ witness s) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ max ca cb * (t + 1) ∧ witness s := by
  have h := hx (a * b) hab
  rw [map_mul] at h
  rcases mul_eq_zero.mp h with ha | hb
  · obtain ⟨s, hs, hu, hw⟩ := left ha hf
    exact ⟨s, hs, hu.trans (Nat.mul_le_mul_right _ (le_max_left ca cb)), hw⟩
  · obtain ⟨s, hs, hu, hw⟩ := right hb hf
    exact ⟨s, hs, hu.trans (Nat.mul_le_mul_right _ (le_max_right ca cb)), hw⟩

end Q473Plus.Exact.Split2070

namespace Q473.Fixed2070

variable {R K V : Type} [CommRing R] [Field K] [AddCommGroup V] [Module K V]
  {r N : ℕ}

noncomputable def poly (C : Fin r → Fin r → Fin r → R) :
    {n : ℕ} → Word (Fin r) n → Fin r → R
  | _, .leaf i => fun k => if i = k then 1 else 0
  | _, .pair x y => fun k =>
      ∑ i, ∑ j, poly C x i * (poly C y j * C i j k)

theorem evalPoly (C : Fin r → Fin r → Fin r → R) (x : R →+* K)
    (w : Word (Fin r) N) (k : Fin r) :
    x (poly C w k) = coords (fun i j m => x (C i j m)) w k := by
  induction w generalizing k with
  | leaf i => simp [poly, coords, apply_ite]
  | pair u v hu hv => simp only [poly, coords, map_sum, map_mul, hu, hv]

noncomputable def fixed (C : Fin r → Fin r → Fin r → R) (L : Fin r → R)
    (w : Word (Fin r) N) := ∑ i, poly C w i * L i

def jac (C : Fin r → Fin r → Fin r → R) (i j k m : Fin r) :=
  ∑ z, (C j k z * C i z m + C k i z * C j z m + C i j z * C k z m)

-- Each leaf supplies one uniform bound for the same witness family.
inductive Tree (f : R) (leaf : Ideal R → ℕ → Prop) : Ideal R → ℕ → Prop
  | done {I c} (h : leaf I c) : Tree f leaf I c
  | empty {I} (h : f ∈ I) : Tree f leaf I 0
  | fork {I : Ideal R} {a b : R} {c d : ℕ} (h : a * b ∈ I)
      (l : Tree f leaf (I ⊔ Ideal.span {a}) c)
      (rgt : Tree f leaf (I ⊔ Ideal.span {b}) d) : Tree f leaf I (max c d)

theorem descend (f : R) (leaf : Ideal R → ℕ → Prop)
    (x : R →+* K) (v : K → WithTop ℕ) (vz : v 0 = ⊤) (t : ℕ)
    (W : ℕ → Prop)
    (base : ∀ J c, leaf J c → J ≤ RingHom.ker x → v (x f) ≤ (t : WithTop ℕ) →
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ c * (t + 1) ∧ W s)
    {I : Ideal R} {c : ℕ} (tree : Tree f leaf I c)
    (hx : I ≤ RingHom.ker x) (hf : v (x f) ≤ (t : WithTop ℕ)) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ c * (t + 1) ∧ W s := by
  induction tree with
  | done h => exact base _ _ h hx hf
  | @empty J h =>
    exact (Q473Plus.Exact.Split2070.noInput J x (fun _ hg => hx hg) f h v vz t hf).elim
  | @fork J a b ca cb h _ _ ihl ihr =>
    apply Q473Plus.Exact.Split2070.split J a b f h x (fun _ hg => hx hg) v t ca cb hf W
    · intro ha _
      exact ihl (sup_le hx (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)))
    · intro hb _
      exact ihr (sup_le hx (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hb)))

theorem exactFixedEntry (hr : r ≤ N) (w : Word (Fin r) N)
    (C : Fin r → Fin r → Fin r → R) (L : Fin r → R)
    (I : Ideal R) (hJ : ∀ i j k m, jac C i j k m ∈ I)
    (leaf : Ideal R → ℕ → Prop) (c : ℕ) (tree : Tree (fixed C L w) leaf I c)
    (x : R →+* K) (hx : I ≤ RingHom.ker x)
    (b : Module.Basis (Fin r) K V) (B : V →ₗ[K] V →ₗ[K] V) (l : V →ₗ[K] K)
    (hc : ∀ i j k, x (C i j k) = constants b B i j k)
    (hl : ∀ i, x (L i) = l (b i))
    (v : K → WithTop ℕ) (vz : v 0 = ⊤) (t : ℕ)
    (hv : v (l (actual b B w)) ≤ (t : WithTop ℕ))
    {Ext : Type} (F : Ext → Type) [∀ e, Field (F e)] [∀ e, Algebra K (F e)]
    [∀ e, FiniteDimensional K (F e)]
    (bounds : ∀ e, Matrix (Fin r) (Fin 3) (F e) →
      Matrix (Fin (3*r)) (Fin (3*r)) (F e) →
      Matrix (Fin (3*r)) (Fin r) (F e) → ℕ → Prop)
    (base : ∀ J d, leaf J d → J ≤ RingHom.ker x → r ≤ N →
      (∀ i j k m, x (jac C i j k m) = 0) →
      v (x (fixed C L w)) ≤ (t : WithTop ℕ) →
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ d * (t + 1) ∧ ∃ e u P Q, bounds e u P Q s) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ c * (t + 1) ∧ ∃ e u P Q, bounds e u P Q s := by
  have he : x (fixed C L w) = l (actual b B w) := by
    rw [← entry_eq b B l w]
    simp only [fixed, entry, map_sum, map_mul, evalPoly, hc, hl]
  exact descend _ leaf x v vz t (fun s => ∃ e u P Q, bounds e u P Q s)
    (fun J d h hj => base J d h hj hr (fun i j k m => hx (hJ i j k m)))
    tree hx (by rw [he]; exact hv)

end Q473.Fixed2070
