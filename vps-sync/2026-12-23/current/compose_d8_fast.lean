import Mathlib

namespace Q473.ComposeD8Fast


namespace Q473.S082215

variable {σ R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

def words (b : L → L → L) (xs : List L) : ℕ → List L
  | 0 => xs
  | n+1 =>
    let ys := words b xs n
    ys.flatMap fun x => ys.map (b x)

def derived (B : L →ₗ[R] L →ₗ[R] L) (M : Submodule R L) : ℕ → Submodule R L
  | 0 => M
  | n+1 =>
    let D := derived B M n
    Submodule.span R {z | ∃ x ∈ D, ∃ y ∈ D, B x y = z}

theorem generates (B : L →ₗ[R] L →ₗ[R] L) (xs : List L) (n : ℕ) :
    derived B (Submodule.span R {x | x ∈ xs}) n =
      Submodule.span R {x | x ∈ words (fun a b => B a b) xs n} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [derived, ih]
    let ys := words (fun a b => B a b) xs n
    let S : Set L := {x | x ∈ ys}
    let T := Submodule.span R {z | z ∈ ys.flatMap (fun x => ys.map (fun y => B x y))}
    have pair : ∀ x ∈ S, ∀ y ∈ S, B x y ∈ T := by
      intro x hx y hy
      apply Submodule.subset_span
      exact List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro z ⟨x, hx, y, hy, rfl⟩
      have left : Submodule.span R S ≤ T.comap (B.flip y) := by
        apply Submodule.span_le.mpr
        intro a ha
        have right : Submodule.span R S ≤ T.comap (B a) :=
          Submodule.span_le.mpr (fun c hc => pair a ha c hc)
        exact right hy
      exact left hx
    · apply Submodule.span_le.mpr
      intro z hz
      change z ∈ ys.flatMap (fun x => ys.map (fun y => B x y)) at hz
      obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      exact Submodule.subset_span ⟨x, Submodule.subset_span hx, y, Submodule.subset_span hy, rfl⟩

theorem equations (B : L →ₗ[R] L →ₗ[R] L) (xs : List L) (n : ℕ)
    {d : ℕ} (act : L →ₗ[R] (Fin d → R)) (p : L → Fin d → MvPolynomial σ ℤ)
    (eval : MvPolynomial σ ℤ →+* R)
    (coord : ∀ x i, eval (p x i) = act x i) :
    (∀ f ∈ (words (fun a b => B a b) xs n).flatMap
      (fun x => (Finset.univ : Finset (Fin d)).toList.map (p x)), eval f = 0) ↔
    ∀ x ∈ derived B (Submodule.span R {x | x ∈ xs}) n, act x = 0 := by
  rw [generates]
  constructor
  · intro h
    have inc : Submodule.span R {x | x ∈ words (fun a b => B a b) xs n} ≤
        LinearMap.ker act := by
      apply Submodule.span_le.mpr
      intro x hx
      apply LinearMap.mem_ker.mpr
      funext i
      rw [← coord]
      exact h _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨i, by simp, rfl⟩⟩)
    exact fun x hx => LinearMap.mem_ker.mp (inc hx)
  · intro h f hf
    obtain ⟨x, hx, hg⟩ := List.mem_flatMap.mp hf
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
    rw [coord, h x (Submodule.subset_span hx)]
    rfl

end Q473.S082215



namespace Q473Plus.Coordinates2228

variable {R I J : Type*} [CommRing R] [Fintype I]

theorem change_basis (p : R) (n c : ℕ) (hn : 2 ≤ n)
    (a : I → R) (A B : I → Matrix J J R) (X : Matrix J J R)
    (old : ∀ i j, ∑ k, a k * A k i j = p ^ c * X i j)
    (close : ∀ k i j, p ^ (n + c) ∣ B k i j - A k i j)
    (small : ∀ i j, p ^ 2 ∣ X i j) :
    ∃ Y : Matrix J J R, ∀ i j,
      (∑ k, a k * B k i j) = p ^ c * Y i j ∧
      p ^ n ∣ Y i j - X i j ∧ p ^ 2 ∣ Y i j := by
  classical
  have diff (i j : J) :
      p ^ (n + c) ∣ (∑ k, a k * B k i j) - p ^ c * X i j := by
    rw [← old i j, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (close k i j) _
  have witness (i j : J) : ∃ z : R, (∑ k, a k * B k i j) - p ^ c * X i j =
      p ^ (n + c) * z := diff i j
  choose d hd using witness
  refine ⟨Matrix.of fun i j => X i j + p ^ n * d i j, ?_⟩
  intro i j
  simp only [Matrix.of_apply]
  refine ⟨?_, ⟨d i j, by ring⟩, dvd_add (small i j)
    (dvd_mul_of_dvd_left (pow_dvd_pow p hn) _)⟩
  have h := hd i j
  rw [pow_add] at h
  linear_combination h

end Q473Plus.Coordinates2228



namespace Q473Plus.S08

theorem conditional2235 {R V I D E : Type*} [CommRing R]
    (ℓ : R) (N A n c h k : ℕ) (B : ℕ → ℕ) (hn : 1 ≤ n)
    (bracket : ℕ → D → V → I → R) (derived : ℕ → E → V → I → R)
    (v : V)
    (witness : ∃ d i, ¬ ℓ ^ (A * (n + c)) ∣ bracket N d v i)
    (vanish : ∀ e i, ℓ ^ k ∣ derived h e v i)
    (growth : ∀ (x : V) (d : D) (i : I) (t : ℕ),
      (¬ ℓ ^ (t + 1) ∣ bracket N d x i) →
      (∀ e, ℓ ^ k ∣ derived h e x i) →
      k ≤ B N * (t + 1) * 2 ^ h) :
    k ≤ B N * A * (n + c) * 2 ^ h ∧
    B N * A * (n + c) * 2 ^ h ≤ B N * A * (1 + c) * n * 2 ^ h := by
  obtain ⟨d, i, hi⟩ := witness
  have nz : A * (n + c) ≠ 0 := by
    intro hz
    apply hi
    rw [hz, pow_zero]
    exact one_dvd _
  have ht : A * (n + c) - 1 + 1 = A * (n + c) := by omega
  constructor
  · have bound := growth v d i (A * (n + c) - 1) (by rw [ht]; exact hi)
      (fun e => vanish e i)
    rw [ht, ← Nat.mul_assoc (B N) A (n + c)] at bound
    exact bound
  · have hc : c ≤ c * n := by simpa using Nat.mul_le_mul_left c hn
    have aux : n + c ≤ (1 + c) * n := by rw [Nat.add_mul, one_mul]; omega
    rw [Nat.mul_assoc (B N * A) (1 + c) n]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ aux)

end Q473Plus.S08

open Q473.S082215 Q473Plus.Coordinates2228 Q473Plus.S08

variable {R L Z W U G E σ : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable {m r : ℕ}

/-- Data of one rank, with the same polynomial list for every specialization.
The first block contains the structure and representation equations. -/
structure Family (R L Z σ : Type*) [CommRing R] [AddCommGroup L] [Module R L]
    (m r : ℕ) where
  ell : R
  z₀ : Z
  basis : List L
  rank_eq : basis.length = r
  rank_le : r ≤ m^2
  bracket : Z → L →ₗ[R] L →ₗ[R] L
  action : Z → L →ₗ[R] (Fin m → R) →ₗ[R] (Fin m → R)
  vector : Z → Fin m → R
  mat : Z → Fin r → Matrix (Fin m) (Fin m) R
  structural : List (MvPolynomial σ ℤ)
  balanced : List (MvPolynomial σ ℤ)
  ev : Z → MvPolynomial σ ℤ →+* R
  poly : Z → L → Fin m → MvPolynomial σ ℤ
  enumerate : ∀ z, balanced = (words (fun a b => bracket z a b) basis (m^2)).flatMap
    (fun x => (Finset.univ : Finset (Fin m)).toList.map (poly z x))
  coord : ∀ z x i, ev z (poly z x i) = action z x (vector z) i

variable (S : Family R L Z σ m r)

def kills (z : Z) : Prop :=
  ∀ x ∈ derived (S.bracket z) (Submodule.span R {x | x ∈ S.basis}) (m^2),
    S.action z x (S.vector z) = 0

def valid (z : Z) : Prop := ∀ f ∈ S.structural, S.ev z f = 0

theorem step2215 (z : Z) :
    (∀ f ∈ S.structural ++ S.balanced, S.ev z f = 0) ↔ valid S z ∧ kills S z := by
  have eqn := equations (S.bracket z) S.basis (m^2)
    (LinearMap.flip (S.action z) (S.vector z)) (S.poly z) (S.ev z) (S.coord z)
  rw [← S.enumerate z] at eqn
  constructor
  · intro h
    exact ⟨fun f hf => h f (List.mem_append.mpr (.inl hf)),
      eqn.mp (fun f hf => h f (List.mem_append.mpr (.inr hf)))⟩
  · rintro ⟨ha,hb⟩ f hf
    exact (List.mem_append.mp hf).elim (ha f) (eqn.mpr hb f)

def depth (m : ℕ) := 2 * m^2 + 12

def silent (A n : ℕ) : Prop :=
  ∀ d ∈ words (fun a b => S.bracket S.z₀ a b) S.basis (m^2), ∀ i,
    S.ell ^ (A * (n + depth m)) ∣ S.action S.z₀ d (S.vector S.z₀) i

structure Lift (A n : ℕ) (close : Z → Prop) : Prop where
  modular : ∀ f ∈ S.structural, S.ell ^ (A * (n + depth m)) ∣ S.ev S.z₀ f
  approx : (∀ f ∈ S.structural ++ S.balanced,
      S.ell ^ (A * (n + depth m)) ∣ S.ev S.z₀ f) →
    ∃ z, close z ∧ ∀ f ∈ S.structural ++ S.balanced, S.ev z f = 0
  primitive : ∀ z, close z → S.vector z ≠ 0
  nearby : ∀ z, close z → ∀ k i j, S.ell ^ (n + depth m) ∣
    S.mat z k i j - S.mat S.z₀ k i j

variable {A n : ℕ} {close : Z → Prop}

theorem step2223 (P : Lift S A n close) (h : silent S A n) :
    ∃ z, close z ∧ S.vector z ≠ 0 ∧ valid S z ∧ kills S z := by
  have modEq : ∀ f ∈ S.structural ++ S.balanced,
      S.ell ^ (A * (n + depth m)) ∣ S.ev S.z₀ f := by
    intro f hf
    rcases List.mem_append.mp hf with ht | ht
    · exact P.modular f ht
    rw [S.enumerate S.z₀] at ht
    obtain ⟨d, hd, he⟩ := List.mem_flatMap.mp ht
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    rw [S.coord]
    exact h d hd i
  obtain ⟨z,hz,he⟩ := P.approx modEq
  exact ⟨z,hz,P.primitive z hz,(step2215 S z).mp he⟩

variable {line : Z → W → Prop}

theorem step2225 (P : Lift S A n close)
    (lie : ∀ z, valid S z → S.vector z ≠ 0 → kills S z → ∃ w, line z w)
    (h : silent S A n) :
    ∃ z w, close z ∧ S.vector z ≠ 0 ∧ valid S z ∧ kills S z ∧ line z w := by
  obtain ⟨z,hz,hv,hs,hk⟩ := step2223 S P h
  obtain ⟨w,hw⟩ := lie z hs hv hk
  exact ⟨z,w,hz,hv,hs,hk,hw⟩

structure Transport (n : ℕ) (line : Z → W → Prop) (U G : Type*)
    (same : G → Prop) (stable : G → W → Prop) where
  coeff : U → Fin r → R
  logU : U → Matrix (Fin m) (Fin m) R
  old : ∀ u i j, ∑ k, coeff u k * S.mat S.z₀ k i j = S.ell ^ depth m * logU u i j
  small : ∀ u i j, S.ell ^ 2 ∣ logU u i j
  expGroup : ∀ z w, line z w → ∀ Y : U → Matrix (Fin m) (Fin m) R,
    (∀ u i j, (∑ k, coeff u k * S.mat z k i j) = S.ell ^ depth m * Y u i j ∧
      S.ell ^ n ∣ Y u i j - logU u i j ∧ S.ell ^ 2 ∣ Y u i j) →
    ∃ g, same g ∧ stable g w

variable {same : G → Prop} {stable : G → W → Prop}

theorem step2228 (P : Lift S A n close) (hn : 2 ≤ n)
    (lie : ∀ z, valid S z → S.vector z ≠ 0 → kills S z → ∃ w, line z w)
    (T : Transport S n line U G same stable) (h : silent S A n) :
    ∃ g w, same g ∧ stable g w := by
  obtain ⟨z,w,hz,_,_,_,hw⟩ := step2225 S P lie h
  choose Y hY using fun u => change_basis S.ell n (depth m) hn (T.coeff u)
    (S.mat S.z₀) (S.mat z) (T.logU u) (T.old u) (P.nearby z hz) (T.small u)
  obtain ⟨g,hg,hs⟩ := T.expGroup z w hw Y hY
  exact ⟨g,w,hg,hs⟩

theorem step2235 (P : Lift S A n close) (hn : 2 ≤ n)
    (lie : ∀ z, valid S z → S.vector z ≠ 0 → kills S z → ∃ w, line z w)
    (T : Transport S n line U G same stable)
    (forbidden : ∀ g w, same g → ¬ stable g w)
    (B : ℕ → ℕ) (h k : ℕ)
    (D : ℕ → E → (Fin m → R) → Fin m → R)
    (fixed : E → Prop) (expDerived : ∀ e, fixed e)
    (logarithm : ∀ e, fixed e → ∀ i, S.ell ^ k ∣ D h e (S.vector S.z₀) i)
    (growth : ∀ (v : Fin m → R) (d : L),
      d ∈ words (fun a b => S.bracket S.z₀ a b) S.basis (m^2) →
      ∀ (i : Fin m) (t : ℕ), (¬ S.ell ^ (t + 1) ∣ S.action S.z₀ d v i) →
        (∀ e, S.ell ^ k ∣ D h e v i) → k ≤ B (m^2) * (t+1) * 2^h) :
    k ≤ B (m^2) * A * (1 + (2 * m^2 + 12)) * n * 2^h := by
  classical
  have bad : ¬ silent S A n := by
    intro all
    obtain ⟨g,w,hg,hw⟩ := step2228 S P hn lie T all
    exact forbidden g w hg hw
  unfold silent at bad
  push_neg at bad
  obtain ⟨d,hd,i,hi⟩ := bad
  let Word := {x : L // x ∈ words (fun a b => S.bracket S.z₀ a b) S.basis (m^2)}
  have bounds := conditional2235 S.ell (m^2) A n (depth m) h k B (by omega)
    (fun _ (x : Word) v => S.action S.z₀ x.val v) D (S.vector S.z₀)
    ⟨⟨d,hd⟩,i,hi⟩ (fun e => logarithm e (expDerived e))
    (fun v x => growth v x.val x.property)
  exact bounds.1.trans bounds.2

#print axioms step2215
#print axioms step2223
#print axioms step2225
#print axioms step2228
#print axioms step2235

end Q473.ComposeD8Fast
