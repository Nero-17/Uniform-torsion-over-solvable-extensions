import Mathlib

namespace Q473.Join2174
open scoped Pointwise
open Filter Topology

/-- The projection identity is used only on a positive homogeneous Lie component. -/
theorem project {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (j : ℕ) (hj : 0 < j) (P : V) (D : V →ₗ[K] V)
    (hom lie : V → Prop) (hh : hom P) (hl : lie P)
    (dynkin : ∀ v, hom v → lie v → D v = (j : K) • v) :
    (j : K)⁻¹ • D P = P := by
  rw [dynkin P hh hl, inv_smul_smul₀ (by exact_mod_cast hj.ne')]

theorem loss (j f l d : ℤ) (hf : -j ≤ f) (hl : -j ≤ l) (hd : -j ≤ d) :
    -3*j ≤ f+l+d := by omega

variable {G : Type} [AddCommGroup G] [UniformSpace G] [IsUniformAddGroup G]
  [NonarchimedeanAddGroup G] [CompleteSpace G]

/-- Degree n+3. The word count records occurrences of X, and the depth
shift by a for each such occurrence comes from multilinearity. -/
theorem tail {W : Type} (F : ℤ → AddSubgroup G) (dec : Antitone F)
    (basis : ∀ U ∈ 𝓝 (0 : G), ∃ m : ℕ, (F m : Set G) ⊆ U)
    (closed : ∀ i, IsClosed (F i : Set G))
    (a : ℕ) (words : ℕ → Finset W) (count : W → ℕ)
    (hasX : ∀ n, ∀ w ∈ words n, 1 ≤ count w)
    (term : ℕ → W → G) (v : ℕ → W → ℤ)
    (coeff : ∀ n, ∀ w ∈ words n, -3*((n : ℤ)+3) ≤ v n w)
    (nested : ∀ n, ∀ w ∈ words n, term n w ∈
      F (12*((n : ℤ)+1) + (a : ℤ)*count w + v n w)) :
    let b := fun n => ∑ w ∈ words n, term n w
    Summable b ∧ (∑' n, b n) ∈ F ((a : ℤ)+1) := by
  intro b
  have depth (n : ℕ) : b n ∈ F ((a : ℤ)+1+n) := by
    apply AddSubgroup.sum_mem
    intro w hw
    have ha := Nat.mul_le_mul_left a (hasX n w hw)
    rw [Nat.mul_one] at ha
    have ha' : (a : ℤ) ≤ (a : ℤ)*count w := by exact_mod_cast ha
    have hv := coeff n w hw
    exact dec (show (a : ℤ)+1+n ≤ 12*((n : ℤ)+1) + (a : ℤ)*count w + v n w by
      omega) (nested n w hw)
  have hs : Summable b := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    rw [Nat.cofinite_eq_atTop]
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨m, hm⟩ := basis U hU
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hm (dec (show (m : ℤ) ≤ (a : ℤ)+1+n by omega) (depth n))
  refine ⟨hs, (closed _).mem_of_tendsto hs.hasSum ?_⟩
  apply Eventually.of_forall
  intro s
  apply AddSubgroup.sum_mem
  intro n _
  exact dec (show (a : ℤ)+1 ≤ (a : ℤ)+1+n by omega) (depth n)

end Q473.Join2174

namespace Q473.Join2174
open scoped Pointwise
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (B : L →ₗ[R] L →ₗ[R] L) (p : R)

def derived : Submodule R L :=
  Submodule.span R {z | ∃ x y, B x y = z}

theorem bracket_mem (x y : L) : B x y ∈ derived B :=
  Submodule.subset_span ⟨x, y, rfl⟩

theorem deep
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (small : ∀ x y, ∃ u, B x y = p ^ 12 • u)
    (x d : L) (hd : d ∈ derived B) :
    ∃ u ∈ derived B, B x d = p ^ 12 • u := by
  unfold derived at hd
  induction hd using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, w, rfl⟩ := hz
    obtain ⟨u, hu⟩ := small x y
    obtain ⟨v, hv⟩ := small x w
    refine ⟨B u w + B y v, (derived B).add_mem (bracket_mem B u w)
      (bracket_mem B y v), ?_⟩
    rw [jac, hu, hv, map_smul, LinearMap.smul_apply, map_smul, smul_add]
  | zero => exact ⟨0, (derived B).zero_mem, by simp⟩
  | add y z _ _ ih ik =>
    obtain ⟨u, hu, eu⟩ := ih
    obtain ⟨v, hv, ev⟩ := ik
    exact ⟨u + v, (derived B).add_mem hu hv, by rw [map_add, eu, ev, smul_add]⟩
  | smul a y _ ih =>
    obtain ⟨u, hu, eu⟩ := ih
    exact ⟨a • u, (derived B).smul_mem a hu, by rw [map_smul, eu, smul_comm]⟩

def iter (d : L) : List L → L
  | [] => d
  | x :: xs => B x (iter d xs)

theorem iter_depth
    (jac : ∀ x y z, B x (B y z) = B (B x y) z + B y (B x z))
    (small : ∀ x y, ∃ u, B x y = p ^ 12 • u)
    (a : ℕ) (d : L) (hd : d ∈ derived B) (xs : List L) :
    ∃ u ∈ derived B, iter B (p ^ a • d) xs = p ^ (a + 12 * xs.length) • u := by
  induction xs with
  | nil => exact ⟨d, hd, by simp [iter]⟩
  | cons x xs ih =>
    obtain ⟨u, hu, eu⟩ := ih
    obtain ⟨v, hv, ev⟩ := deep B p jac small x u hu
    refine ⟨v, hv, ?_⟩
    rw [iter, eu, map_smul, ev, smul_smul, ← pow_add, List.length_cons,
      Nat.mul_succ, Nat.add_assoc]

theorem coefficient_bound (a j c : ℤ) (hj : 3 ≤ j) (hc : -3 * j ≤ c) :
    a + 1 ≤ a + 12 * (j - 2) - 3 * j ∧
    a + 12 * (j - 2) - 3 * j ≤ a + 12 * (j - 2) + c := by
  omega

end Q473.Join2174

namespace Q473.Join2174
open scoped Pointwise
open Filter Topology
variable {G W : Type} [AddCommGroup G] [UniformSpace G] [IsUniformAddGroup G]
  [NonarchimedeanAddGroup G] [CompleteSpace G]

structure Series (F : ℤ → AddSubgroup G) (a : ℕ) (W : Type) where
  words : ℕ → Finset W
  count : W → ℕ
  pos : ∀ n, ∀ w ∈ words n, 1 ≤ count w
  term : ℕ → W → G
  f : ℕ → W → ℤ
  l : ℕ → W → ℤ
  d : ℕ → W → ℤ
  costs : ∀ n, ∀ w ∈ words n, -((n : ℤ)+3) ≤ f n w ∧
    -((n : ℤ)+3) ≤ l n w ∧ -((n : ℤ)+3) ≤ d n w
  depth : ∀ n, ∀ w ∈ words n, term n w ∈
    F (12*((n : ℤ)+1) + (a : ℤ)*count w + (f n w + l n w + d n w))

variable {F : ℤ → AddSubgroup G} {a : ℕ}
def blocks (s : Series F a W) (n : ℕ) := ∑ w ∈ s.words n, s.term n w

theorem reduce (dec : Antitone F)
    (basis : ∀ U ∈ 𝓝 (0 : G), ∃ m : ℕ, (F m : Set G) ⊆ U)
    (closed : ∀ i, IsClosed (F i : Set G))
    (s : Series F a W) :
    Summable (blocks s) ∧ (∑' n, blocks s n) ∈ F ((a : ℤ)+1) := by
  exact tail F dec basis closed a s.words s.count s.pos s.term
    (fun n w => s.f n w + s.l n w + s.d n w)
    (fun n w hw => loss _ _ _ _ (s.costs n w hw).1
      (s.costs n w hw).2.1 (s.costs n w hw).2.2) s.depth

theorem passage (dec : Antitone F)
    (basis : ∀ U ∈ 𝓝 (0 : G), ∃ m : ℕ, (F m : Set G) ⊆ U)
    (closed : ∀ i, IsClosed (F i : Set G))
    (L₁ : AddSubgroup G) (inc : F 1 ≤ L₁)
    (X Y q scaledBracket prod comm : G)
    (p : Series F 0 W) (c : Series F a W)
    (hq : q ∈ L₁)
    (hp : prod = X + Y + q + ∑' n, blocks p n)
    (hc : comm = scaledBracket + ∑' n, blocks c n) :
    Summable (blocks p) ∧ Summable (blocks c) ∧
    prod - (X + Y) ∈ L₁ ∧ comm - scaledBracket ∈ F ((a : ℤ)+1) := by
  obtain ⟨sp, mp⟩ := reduce dec basis closed p
  obtain ⟨sc, mc⟩ := reduce dec basis closed c
  refine ⟨sp, sc, ?_, ?_⟩
  · rw [hp, add_assoc (X + Y), add_sub_cancel_left]
    exact L₁.add_mem hq (inc (by simpa using mp))
  · rw [hc, add_sub_cancel_left]
    exact mc

theorem quadratic {A : Type} [Ring A] (x y xx yy : A)
    (hx : xx + xx = x*x) (hy : yy + yy = y*y) :
    xx + x*y + yy + (x+y)*(-x) + xx + y*(-y) + yy = x*y - y*x := by
  calc
    _ = (xx + xx - x*x) + (yy + yy - y*y) + (x*y - y*x) := by noncomm_ring
    _ = _ := by rw [hx, hy]; simp

end Q473.Join2174

namespace Q473.Join2174
open scoped Pointwise
variable {R L H W : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [UniformSpace L] [IsUniformAddGroup L] [NonarchimedeanAddGroup L]
  [CompleteSpace L] [Group H]

theorem group_passage (B : L →ₗ[R] L →ₗ[R] L) (r : R)
    (exp : L → H) (log : H → L)
    (F : ℤ → AddSubgroup L) (dec : Antitone F)
    (basis : ∀ U ∈ nhds (0 : L), ∃ m : ℕ, (F m : Set L) ⊆ U)
    (closed : ∀ i, IsClosed (F i : Set L))
    (fil : ∀ (n : ℕ) z, z ∈ F n ↔ ∃ d ∈ derived B, z = r^n • d)
    (inc : F 1 ≤ (r • (⊤ : Submodule R L)).toAddSubgroup)
    (X Y : L) (a : ℕ) (q : L)
    (p : Series F 0 W) (c : Series F a W)
    (hq : q ∈ r • (⊤ : Submodule R L))
    (hp : log (exp X * exp Y) = X + Y + q + ∑' n, blocks p n)
    (hc : log (exp (r^a • X) * exp Y * (exp (r^a • X))⁻¹ * (exp Y)⁻¹) =
      r^a • B X Y + ∑' n, blocks c n) :
    log (exp X * exp Y) - (X + Y) ∈ r • (⊤ : Submodule R L) ∧
    ∃ d ∈ derived B, log (exp (r^a • X) * exp Y * (exp (r^a • X))⁻¹ * (exp Y)⁻¹)
      - r^a • B X Y = r^(a+1) • d := by
  have h := passage dec basis closed _ inc X Y q (r^a • B X Y) _ _ p c hq hp hc
  exact ⟨h.2.2.1, (fil (a+1) _).mp (by simpa using h.2.2.2)⟩
end Q473.Join2174
