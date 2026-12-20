import Mathlib
import TowerVol24Full
section

namespace CEVolume

theorem isClopen_marked_union {C X : Type*} [Finite C] [TopologicalSpace X]
    (S : C → Set X) (closed : ∀ i, IsClosed (S i))
    (disj : Pairwise (fun i j => Disjoint (S i) (S j)))
    (cover : (⋃ i, S i) = Set.univ) (marked : Set C) :
    IsClopen (⋃ i ∈ marked, S i) := by
  classical
  have hc (s : Set C) : IsClosed (⋃ i ∈ s, S i) :=
    isClosed_iUnion_of_finite (fun i => isClosed_iUnion_of_finite (fun _ => closed i))
  have he : (⋃ i ∈ marked, S i)ᶜ = ⋃ i ∈ markedᶜ, S i := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (show x ∈ ⋃ i, S i by simp [cover])
      exact Set.mem_iUnion₂.mpr ⟨i, fun h => hx (Set.mem_iUnion₂.mpr ⟨i, h, hi⟩), hi⟩
    · intro hx hy
      obtain ⟨i, h, hi⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨j, k, hj⟩ := Set.mem_iUnion₂.mp hy
      exact Set.disjoint_left.mp (disj (show i ≠ j from fun e => h (e.symm ▸ k))) hi hj
  refine ⟨hc marked, isClosed_compl_iff.mp ?_⟩
  rw [he]
  exact hc markedᶜ

end CEVolume
end
section

namespace CEVolume

theorem cost {G : Type*} [AddCommGroup G] (H L E : G)
    (m q k j : ℕ) (hm : m = q * k) (hj : j ≤ m) :
    m • (2 • H) - m • L + j • E =
      k • (q • (H - L)) + (m - j) • H + j • (H + E) := by
  have h : (m - j) • H = m • H - j • H := by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hj]
  rw [← mul_smul k q, Nat.mul_comm k q, ← hm, smul_sub, smul_add j,
    two_smul, smul_add, h]
  abel

end CEVolume
end
section

namespace CEVolume

theorem discEquiv {C D : Type*} [Fintype C] [Fintype D]
    (e deg : C → ℕ)
    (f : (Σ x : C, Fin (e x) × Fin (deg x)) → D)
    (hf : Function.Injective f)
    (hcard : (∑ x : C, e x * deg x) = Fintype.card D) :
    ∃ E : (Σ x : C, Fin (e x) × Fin (deg x)) ≃ D, ∀ a, E a = f a := by
  have heq : Fintype.card (Σ x : C, Fin (e x) × Fin (deg x)) =
      Fintype.card D := by
    simpa only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin] using hcard
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hf, heq⟩), fun _ => rfl⟩

end CEVolume
end
section

namespace CEVolume

theorem discInj {D : Type*} (σ : Equiv.Perm D) (d : D) (e : ℕ)
    (h : ∀ k : ℕ, 0 < k → k < e → (σ ^ k) d ≠ d) :
    Function.Injective (fun j : Fin e => (σ ^ j.val) d) := by
  have sep (i j : Fin e) (hlt : i.val < j.val) :
      (σ ^ i.val) d ≠ (σ ^ j.val) d := by
    intro heq
    apply h (j.val - i.val) (by omega) (by omega)
    apply (σ ^ i.val).injective
    change ((σ ^ i.val) * (σ ^ (j.val - i.val))) d = (σ ^ i.val) d
    rw [← pow_add, Nat.add_sub_of_le hlt.le]
    exact heq.symm
  intro i j hij
  rcases lt_trichotomy i.val j.val with hij' | hij' | hij'
  · exact (sep i j hij' hij).elim
  · exact Fin.ext hij'
  · exact (sep j i hij' hij.symm).elim

end CEVolume
end
section

namespace CEVolume

theorem discStep {D : Type*} (σ : Equiv.Perm D) (d : D) {e : ℕ} [NeZero e]
    (h : (σ ^ e) d = d) (j : Fin e) :
    σ ((σ ^ j.val) d) = (σ ^ (j + 1 : Fin e).val) d := by
  have step : σ ((σ ^ j.val) d) = (σ ^ (j.val + 1)) d := by
    rw [pow_succ']
    rfl
  rw [step]
  cases e with
  | zero => exact Fin.elim0 j
  | succ n =>
    rw [Fin.val_add_one]
    split
    · have last : j.val + 1 = n + 1 := by have hlast : (Fin.last n).val = n := rfl; omega
      rw [last, h, pow_zero]
      rfl
    · rfl

end CEVolume
end
section
namespace CEVolume
theorem discPresentation {C D : Type} [Fintype C] [Fintype D]
    (σ : Equiv.Perm D) (e deg : C → ℕ) [∀ x, NeZero (e x)]
    (d : ∀ x, Fin (deg x) → D)
    (period : ∀ x k, (σ ^ e x) (d x k) = d x k)
    (minimal : ∀ x k a, 0 < a → a < e x → (σ ^ a) (d x k) ≠ d x k)
    (sep : ∀ x y k l (i : Fin (e x)) (j : Fin (e y)),
      (σ ^ i.val) (d x k) = (σ ^ j.val) (d y l) →
      (⟨x,k⟩ : Σ t, Fin (deg t)) = ⟨y,l⟩)
    (card : ∑ x, e x * deg x = Fintype.card D) :
    ∃ E : (Σ x, Fin (e x) × Fin (deg x)) ≃ D,
      ∀ x j k, σ (E ⟨x,j,k⟩) = E ⟨x,j+1,k⟩ := by
  let f : (Σ x, Fin (e x) × Fin (deg x)) → D :=
    fun a => (σ ^ a.2.1.val) (d a.1 a.2.2)
  have hf : Function.Injective f := by
    rintro ⟨x,i,k⟩ ⟨y,j,l⟩ h
    have hxy := sep x y k l i j h
    obtain rfl : x = y := congrArg Sigma.fst hxy
    have hkl : k = l := eq_of_heq (Sigma.mk.inj hxy).2
    subst l
    have hij : i = j := discInj σ (d x k) (e x) (minimal x k) h
    subst j
    rfl
  obtain ⟨E,hE⟩ := discEquiv e deg f hf card
  refine ⟨E, ?_⟩
  intro x j k
  rw [hE, hE]
  exact discStep σ (d x k) (period x k) j
end CEVolume
end
section

namespace CEVolume

variable {I : Type*} [Fintype I]

theorem weighted_zero_forall {a b : I → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i)
    (h : ∑ i, a i * b i = 0) : ∀ i, b i = 0 := by
  intro i
  have hi : a i * b i ≤ ∑ j, a j * b j :=
    Finset.single_le_sum (f := fun j => a j * b j)
      (fun j _ => mul_nonneg (ha j).le (hb j)) (Finset.mem_univ i)
  rw [h] at hi
  exact le_antisymm (le_of_not_gt fun hp => (mul_pos (ha i) hp).not_ge hi) (hb i)

theorem common_zero_face {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : Set E) (L : I → E →ₗ[ℝ] ℝ) (a : I → ℝ)
    (ha : ∀ i, 0 < a i) (hL : ∀ x ∈ s, ∀ i, 0 ≤ L i x) :
    {x ∈ s | (∑ i, a i * L i x) = 0} = {x ∈ s | ∀ i, L i x = 0} := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, weighted_zero_forall (b := fun i => L i x) ha (hL x hx) h⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, Finset.sum_eq_zero fun i _ => by rw [h i, mul_zero]⟩

end CEVolume
end
section

namespace CEVolume

variable {G : Type*} [Group G] (H : Subgroup G) [H.Normal]

theorem mem_of_fixed {g : G} (x : G ⧸ H) (hx : g • x = x) : g ∈ H := by
  have h : QuotientGroup.mk' H g * x = 1 * x := by
    rw [one_mul]
    exact hx
  exact (QuotientGroup.eq_one_iff g).mp (mul_right_cancel h)

theorem fixed_of_mem {g : G} (hg : g ∈ H) (x : G ⧸ H) : g • x = x := by
  change QuotientGroup.mk' H g * x = x
  have h : QuotientGroup.mk' H g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
  rw [h, one_mul]

theorem exists_fixed_iff_mem (g : G) : (∃ x : G ⧸ H, g • x = x) ↔ g ∈ H := by
  constructor
  · rintro ⟨x, hx⟩
    exact mem_of_fixed H x hx
  · intro hg
    exact ⟨1, fixed_of_mem H hg 1⟩

end CEVolume
end
section

namespace CEVolume

theorem orderOf_map_of_ker_torsionFree {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hker : ∀ x : G, x ∈ f.ker → IsOfFinOrder x → x = 1)
    (g : G) (hg : IsOfFinOrder g) : orderOf (f g) = orderOf g := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  · apply orderOf_dvd_of_pow_eq_one
    apply hker
    · change f (g ^ orderOf (f g)) = 1
      rw [map_pow, pow_orderOf_eq_one]
    · exact hg.pow

end CEVolume
end
section

namespace CEVolume

open Module

theorem finrank_layers_le {K : Type*} [Field K]
    (V : ℕ → Type*) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    [∀ j, FiniteDimensional K (V j)]
    (W : Type*) [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (m : ℕ)
    (layers : ∀ j < m, ∃ (i : V (j + 1) →ₗ[K] V j) (f : V j →ₗ[K] W),
      Function.Injective i ∧ LinearMap.range i = LinearMap.ker f) :
    finrank K (V 0) ≤ finrank K (V m) + m * finrank K W := by
  have bound : ∀ n ≤ m, finrank K (V 0) ≤ finrank K (V n) + n * finrank K W := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      obtain ⟨i, f, _, heq⟩ := layers n hn
      have hker : finrank K (LinearMap.ker f) ≤ finrank K (V (n + 1)) := by
        rw [← heq]
        exact LinearMap.finrank_range_le i
      have hrange := (LinearMap.range f).finrank_le
      have hdim := f.finrank_range_add_finrank_ker
      have hprev := ih (Nat.le_of_succ_le hn)
      rw [Nat.succ_mul]
      omega
  exact bound m le_rfl

end CEVolume
end
section

namespace CEVolume

variable {I G H : Type*} [Fintype I] [CommGroup G] [CommGroup H]

theorem rayLoop_pow (γ : I → G) (v : I → ℕ) (a : ℕ) :
    (∏ i, γ i ^ v i) ^ a = ∏ i, γ i ^ (a * v i) := by
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, Nat.mul_comm]

theorem map_rayLoop_pow (φ : G →* H) (γ : I → G) (v : I → ℕ) (a : ℕ) :
    φ ((∏ i, γ i ^ v i) ^ a) = ∏ i, φ (γ i) ^ (a * v i) := by
  rw [rayLoop_pow, map_prod]
  exact Finset.prod_congr rfl fun i _ => map_pow φ _ _

theorem rayLoop_map_pow {K : Type*} [Group K] (φ : G →* K)
    (γ : I → G) (v : I → ℕ) (a : ℕ) :
    φ (∏ i, γ i ^ v i) ^ a = φ (∏ i, γ i ^ (a * v i)) := by
  rw [← map_pow, rayLoop_pow]

end CEVolume
end
section

open Filter Topology

namespace CEVolume

theorem loss_liminf {J : Type*} [Fintype J] (v d : ℕ → ℝ) (c : ℝ)
    (A : J → ℝ) (ρ : ℕ → J → ℝ) (hd : ∀ n, 0 < d n)
    (hρ : ∀ i, Tendsto (fun n => ρ n i / d n) atTop (𝓝 0))
    (hv : ∀ n, d n * c - ∑ i, A i * ρ n i ≤ v n)
    (hco : IsCoboundedUnder (· ≥ ·) atTop (fun n => v n / d n)) :
    c ≤ liminf (fun n => v n / d n) atTop := by
  have ht : Tendsto (fun n => ∑ i, A i * (ρ n i / d n)) atTop (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ
      (fun i _ => (hρ i).const_mul (A i)))
  have hs : Tendsto (fun n => c - ∑ i, A i * (ρ n i / d n)) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub ht
  apply le_of_forall_lt
  intro b hb
  obtain ⟨a, hba, hac⟩ := exists_between hb
  apply lt_of_lt_of_le hba
  apply le_liminf_of_le hco
  filter_upwards [hs.eventually (Ioi_mem_nhds hac)] with n hn
  change a < c - ∑ i, A i * (ρ n i / d n) at hn
  apply le_trans (le_of_lt hn)
  have h := div_le_div_of_nonneg_right (hv n) (hd n).le
  rw [sub_div, mul_comm (d n), mul_div_cancel_right₀ _ (hd n).ne',
    Finset.sum_div] at h
  simpa only [mul_div_assoc] using h

end CEVolume
end
section

namespace CEVolume

theorem pow_ne_one_and_le_max {G : Type*} [Group G] (g : G)
    {e : ℕ} (he : 0 < e) {ε w : ℝ} (hε : 0 < ε) (hw : 0 < w)
    (hfinite : orderOf g ≠ 0 → e < orderOf g)
    (hinfinite : orderOf g = 0 → ε * e * w < 1) :
    g ^ e ≠ 1 ∧ e ≤ max (orderOf g) ⌈1 / (ε * w)⌉₊ := by
  constructor
  · intro h
    have hd := orderOf_dvd_of_pow_eq_one h
    by_cases hg : orderOf g = 0
    · rw [hg, zero_dvd_iff] at hd
      exact he.ne' hd
    · exact (not_lt_of_ge (Nat.le_of_dvd he hd)) (hfinite hg)
  · by_cases hg : orderOf g = 0
    · apply le_max_of_le_right
      have h : (e : ℝ) < 1 / (ε * w) := by
        apply (lt_div_iff₀ (mul_pos hε hw)).2
        rw [← mul_assoc, mul_comm (e : ℝ) ε]
        exact hinfinite hg
      exact_mod_cast h.le.trans (Nat.le_ceil _)
    · exact le_max_of_le_left (hfinite hg).le

end CEVolume
end
section

open Filter Topology

namespace CEVolume

theorem peak (a : ℕ → ℝ) (hp : 0 < limsup a atTop)
    (hb : IsBoundedUnder (· ≤ ·) atTop a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (a ∘ φ) atTop (𝓝 (limsup a atTop)) ∧
      ∀ᶠ n in atTop, limsup a atTop / 2 ≤ a (φ n) := by
  have hc : IsCoboundedUnder (· ≤ ·) atTop a := by
    change BddBelow {b : ℝ | ∀ᶠ x in map a atTop, x ≤ b}
    by_contra h
    exact hp.ne' (Real.sInf_of_not_bddBelow h)
  obtain ⟨φ, hφ, ht⟩ := (isGreatest_mapClusterPt_limsup hc hb).1.tendsto_subseq
  exact ⟨φ, hφ, ht, (ht.eventually (Ioi_mem_nhds (half_lt_self hp))).mono
    (fun _ h => le_of_lt h)⟩

end CEVolume
end
section

namespace CEVolume

theorem finrank_blocks {K : Type*} [Field K] {C : Type*} [Fintype C]
    (V : C → Type*) [∀ c, AddCommGroup (V c)] [∀ c, Module K (V c)]
    [∀ c, FiniteDimensional K (V c)] (e deg : C → ℕ)
    (hdeg : ∀ c, Module.finrank K (V c) = deg c) :
    Module.finrank K (∀ c, Fin (e c) → V c) = ∑ c, e c * deg c := by
  classical
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Module.finrank_pi_fintype]
  simp [hdeg]

end CEVolume
end
section

open Filter Topology

namespace CEVolume

theorem limsup_sandwich (a b err : ℕ → ℝ) (d : ℝ) (hd : 0 < d)
    (ha : ∃ C : ℝ, ∀ᶠ n in atTop, |a n| ≤ C)
    (he : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |b n - d * a n| ≤ err n) :
    limsup b atTop = d * limsup a atTop := by
  obtain ⟨C, hC⟩ := ha
  let U (f : ℕ → ℝ) : Set ℝ := {x | ∀ᶠ n in atTop, f n ≤ x}
  change sInf (U b) = d * sInf (U a)
  have haU : (U a).Nonempty := ⟨C, hC.mono fun n hn => (abs_le.mp hn).2⟩
  have haL : BddBelow (U a) := by
    refine ⟨-C, fun x hx => ?_⟩
    obtain ⟨n, hn, hx'⟩ := (hC.and hx).exists
    exact (abs_le.mp hn).1.trans hx'
  have hbU : (U b).Nonempty := by
    refine ⟨d * C + 1, ?_⟩
    change ∀ᶠ n in atTop, b n ≤ d * C + 1
    filter_upwards [hC, h, he.eventually (gt_mem_nhds zero_lt_one)] with n hn hh en
    linarith [(abs_le.mp hh).2, mul_le_mul_of_nonneg_left (abs_le.mp hn).2 hd.le]
  have hbL : BddBelow (U b) := by
    refine ⟨d * (-C) - 1, fun x hx => ?_⟩
    obtain ⟨n, hn, hh, en, hx'⟩ :=
      (hC.and (h.and ((he.eventually (gt_mem_nhds zero_lt_one)).and hx))).exists
    linarith [(abs_le.mp hh).1, mul_le_mul_of_nonneg_left (abs_le.mp hn).1 hd.le]
  apply le_antisymm
  · rw [← div_le_iff₀' hd]
    apply le_csInf haU
    intro x hx
    rw [div_le_iff₀' hd]
    apply le_of_forall_pos_le_add
    intro ε hε
    apply csInf_le hbL
    change ∀ᶠ n in atTop, a n ≤ x at hx
    change ∀ᶠ n in atTop, b n ≤ d * x + ε
    filter_upwards [hx, h, he.eventually (gt_mem_nhds hε)] with n hn hh en
    linarith [(abs_le.mp hh).2, mul_le_mul_of_nonneg_left hn hd.le]
  · apply le_csInf hbU
    intro x hx
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [← le_div_iff₀' hd]
    apply csInf_le haL
    change ∀ᶠ n in atTop, b n ≤ x at hx
    change ∀ᶠ n in atTop, a n ≤ (x + ε) / d
    filter_upwards [hx, h, he.eventually (gt_mem_nhds hε)] with n hn hh en
    rw [le_div_iff₀' hd]
    linarith [(abs_le.mp hh).1]

end CEVolume
end
section

namespace CEVolume

theorem finite_short {I : Type*} [Fintype I] {ε : ℝ} (hε : 0 < ε) :
    {v : I → ℕ | ε * (↑(∑ i, v i) : ℝ) < 1}.Finite := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  refine (Set.finite_range (fun w : I → Fin n => fun i => (w i).val)).subset ?_
  intro v hv
  change ε * (↑(∑ i, v i) : ℝ) < 1 at hv
  have hs : (↑(∑ i, v i) : ℝ) < (n : ℝ) :=
    lt_trans ((lt_div_iff₀ hε).2 (by rwa [mul_comm])) hn
  have ht : (∑ i, v i) < n := by exact_mod_cast hs
  have hi (i : I) : v i < n :=
    lt_of_le_of_lt (Finset.single_le_sum (f := v)
      (fun j _ => Nat.zero_le (v j)) (Finset.mem_univ i)) ht
  exact ⟨fun i => ⟨v i, hi i⟩, rfl⟩

end CEVolume
end
section

namespace CEVolume

theorem zeros (ε e s w : ℝ) (finite marked : Prop)
    [Decidable finite] [Decidable marked]
    (hε : 0 < ε) (he : 1 ≤ e) (hs : 0 < s) (hw : 0 ≤ w)
    (hm : ε * w < 1 → (if finite then e < s else ε * e * w < 1) → marked) :
    1 ≤ ε * e * w + (if finite ∧ ε * w < 1 then e / s else 0) +
      (if marked then e else 0) := by
  have he0 : 0 ≤ e := by linarith
  have hprod : 0 ≤ ε * e * w := by positivity
  have hdiv : 0 ≤ (if finite ∧ ε * w < 1 then e / s else 0) := by
    split <;> positivity
  by_cases h : marked
  · rw [if_pos h]
    linarith
  rw [if_neg h, add_zero]
  by_cases hsmall : ε * w < 1
  · have hn := mt (hm hsmall) h
    by_cases hf : finite
    · rw [if_pos hf] at hn
      rw [if_pos (And.intro hf hsmall)]
      have hd : 1 ≤ e / s := (le_div_iff₀ hs).mpr (by simpa using (le_of_not_gt hn))
      linarith
    · rw [if_neg hf] at hn
      exact le_add_of_le_of_nonneg (le_of_not_gt hn) hdiv
  · apply le_add_of_le_of_nonneg _ hdiv
    calc
      1 ≤ ε * w * e := by
        simpa using (mul_le_mul (le_of_not_gt hsmall) he (by norm_num) (by positivity))
      _ = ε * e * w := by ring

end CEVolume
end
open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

open scoped Classical
open Fin.CommRing in
theorem tower_vol53_disc_limit {ι J : Type} [Fintype J]
    {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    {P : Type} [Group P] (ρ : J → P) (eps : J → ℝ) (pos : ∀ i, 0 < eps i)
    (σ : ∀ n, J → Equiv.Perm (D n))
    (null : ∀ i k, ρ i ^ (k : ℕ) ≠ 1 → Tendsto (fun n =>
      ((fixedSheets (σ n i) k).card : ℝ) / Fintype.card (D n)) atTop (𝓝 0))
    {C : ℕ → J → Type} [∀ n i, Fintype (C n i)]
    (e deg : ∀ n i, C n i → ℕ) [∀ n i x, NeZero (e n i x)]
    (d : ∀ n i x, Fin (deg n i x) → D n)
    (period : ∀ n i x k, (σ n i ^ e n i x) (d n i x k) = d n i x k)
    (minimal : ∀ n i x k a, 0 < a → a < e n i x → (σ n i ^ a) (d n i x k) ≠ d n i x k)
    (sep : ∀ n i x y k l (a : Fin (e n i x)) (b : Fin (e n i y)),
      (σ n i ^ a.val) (d n i x k) = (σ n i ^ b.val) (d n i y l) →
      (⟨x,k⟩ : Σ t, Fin (deg n i t)) = ⟨y,l⟩)
    (card : ∀ n i, ∑ x, e n i x * deg n i x = Fintype.card (D n))
    {r : ℕ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {X : ℕ → ∀ k, Resolution ι (m k)}
    {W : ℕ → Type} [∀ n, Field (W n)] [∀ n, Algebra ℂ (W n)]
    {v : ℕ → ℝ} (charts : ∀ n, RegularSectionCharts r m (X n) (W n) (v n))
    (upper : ∀ n, ∀ t : ℝ, v n < t → ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t)
    (Z : ℕ → Scheme.{0}) [∀ n, AlgebraicGeometry.IsIntegral (Z n)]
    [∀ n, Algebra ℂ (Z n).functionField]
    {I : ℕ → Type} [∀ n, Finite (I n)]
    (U : ∀ n, I n → (Z n).Opens) [∀ n j, Nonempty (U n j)]
    [∀ n j, Algebra ℂ Γ(Z n, U n j)]
    (hZ : ∀ n j (z : ℂ), (Z n).germToFunctionField (U n j)
      (algebraMap ℂ Γ(Z n, U n j) z) = algebraMap ℂ (Z n).functionField z)
    (w : ∀ n, ℕ → I n → (Z n).functionFieldˣ)
    (x : ∀ n, J → ∀ j, Γ(Z n, U n j))
    {A : ℕ → ℕ → Type} [∀ n k, AddCommGroup (A n k)] [∀ n k, Module ℂ (A n k)]
    [∀ n k, FiniteDimensional ℂ (A n k)]
    (chart : ∀ n k j, A n k →ₗ[ℂ] Γ(Z n, U n j))
    (generic : ∀ n k, A n k →ₗ[ℂ] (Z n).functionField)
    (matching : ∀ n k t j, genericSection (Z n) (U n) (w n k) j (hZ n j)
      (chart n k j t) = generic n k t)
    (hg : ∀ n k, Function.Injective (generic n k))
    (extension : ∀ n k, ↥(markedCoefficientSpace (Z n) (U n) (hZ n) (w n k) (m k) (x n))
      →ₗ[ℂ] (X n k).regular)
    (he : ∀ n k, Function.Injective (extension n k))
    (hx : ∀ n i j, x n i j ≠ 0)
    [∀ n i j, IsNoetherianRing (Fibre (x n i) j)]
    (B : ∀ n k i, BoundaryAtlas (chart n k) (x n i) (m k))
    [∀ n k i, FiniteDimensional ℂ (B n k i).sections]
    (p : ℕ → J → Polynomial ℝ) (degree : ∀ n i, (p n i).natDegree ≤ r)
    (hilbert : ∀ n i, ∀ᶠ k in atTop, (finrank ℂ (B n k i).sections : ℝ) = (p n i).eval (m k : ℝ))
    {K : Type} [Field K] [Algebra ℂ K]
    [∀ n, Algebra K ((Z n).functionField)] 
    {H : ℕ → Type} [∀ k, AddCommGroup (H k)] [∀ k, Module ℂ (H k)]
    [∀ k, FiniteDimensional ℂ (H k)]
    {R S : ℕ → ℕ → Type}
    [∀ n k, AddCommGroup (R n k)] [∀ n k, Module ℂ (R n k)]
    [∀ n k, FiniteDimensional ℂ (R n k)]
    [∀ n k, AddCommGroup (S n k)] [∀ n k, Module ℂ (S n k)]
    [∀ n k, FiniteDimensional ℂ (S n k)]
    (b : ∀ n, D n → (Z n).functionField) (ind : ∀ n, LinearIndependent K (b n))
    (base : ∀ k, H k →ₗ[ℂ] K) (inj : ∀ k, Function.Injective (base k))
    (t : ∀ n k, H k →ₗ[ℂ] R n k) 
    (lift : ∀ n k, D n → (LinearMap.ker (t n k)) →ₗ[ℂ] A n k)
    (clear : ∀ n k i u, generic n k (lift n k i u) = base k u.val • b n i)
    (emb : ∀ n, ∀ᶠ k in atTop, ∃ f : R n k →ₗ[ℂ] S n k, Function.Injective f)
    (q : ℕ → Polynomial ℝ) (qdeg : ∀ n, (q n).natDegree ≤ r)
    (hilb : ∀ n, ∀ᶠ k in atTop, (finrank ℂ (S n k) : ℝ) = (q n).eval (m k : ℝ))
    (bounded : ∃ M : ℝ, ∀ᶠ k in atTop,
      ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (H k) ≤ M)
    {c : ℝ} (hc : 0 < c) (big : ∀ N : ℕ, ∃ k ≥ N,
      c ≤ ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (H k))
    (weight : J → ℝ)
    (coefficient : ∀ n i, ((r+1).factorial : ℝ) * (p n i).coeff r = weight i *
      ((∑ x ∈ discMarked (ρ i) (eps i) (e n i), e n i x * deg n i x : ℕ) : ℝ)) :
    0 < liminf (fun n => ENNReal.ofReal
      (sInf {t : ℝ | ∀ᶠ k in atTop,
        ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) * finrank ℂ (X n k).regular ≤ t} /
        (Fintype.card (D n) : ℝ))) atTop := by
  choose E step using fun n i => CEVolume.discPresentation (σ n i) (e n i) (deg n i)
    (d n i) (period n i) (minimal n i) (sep n i) (card n i)
  exact tower_vol24_full_limit (C := C) ρ eps pos σ null e deg E step hm charts upper
    Z U hZ w x chart generic matching hg extension he hx B p degree hilbert
    b ind base inj t lift clear emb q qdeg hilb bounded hc big weight coefficient
end Q473Plus.Cad


