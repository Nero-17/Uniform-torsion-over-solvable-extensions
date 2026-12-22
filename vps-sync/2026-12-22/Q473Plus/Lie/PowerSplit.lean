import Q473Plus.Lie.Enlarged
import Q473Plus.Lie.PowerFixed
import Q473Plus.Exact.RealizationBracket
import Q473Plus.Exact.ConjugateLog
import Q473Plus.Lie.Nested
namespace Q473Plus.Exact
theorem iterate_growth {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]
    (F : Module.End ℤ_[p] V) (L : Submodule ℤ_[p] V)
    (h : ∀ y ∈ L, ∃ z ∈ L, F y - y = (p : ℤ_[p]) • z)
    (n : ℕ) (y : V) (hy : y ∈ L) :
    ∃ z ∈ L, (F^(p^n)) y - y = (p : ℤ_[p])^(n+1) • z := by
  have aux (z : V) (hz : z ∈ L) (i : ℕ) :
      ∃ w ∈ L, (F^i) z = z + (p : ℤ_[p]) • w := by
    induction i with
    | zero => exact ⟨0, L.zero_mem, by simp⟩
    | succ i ih =>
      obtain ⟨w, hw, ew⟩ := ih
      obtain ⟨u, hu, eu⟩ := h _ (L.add_mem hz (L.smul_mem (p : ℤ_[p]) hw))
      refine ⟨w + u, L.add_mem hw hu, ?_⟩
      rw [pow_succ', mul_apply_eq_comp, ew, sub_eq_iff_eq_add.mp eu, smul_add]
      abel
  induction n with
  | zero => simpa using h y hy
  | succ n ih =>
    obtain ⟨z, hz, ez⟩ := ih
    choose w hw ew using fun i : ℕ => aux z hz (p^n * i)
    refine ⟨z + ∑ i ∈ Finset.range p, w i, L.add_mem hz (L.sum_mem fun i _ => hw i), ?_⟩
    have step (i : ℕ) :
        ((F^(p^n))^(i+1)) y - ((F^(p^n))^i) y =
          (p : ℤ_[p])^(n+1) • (z + (p : ℤ_[p]) • w i) := by
      rw [pow_succ, mul_apply_eq_comp, ← map_sub, ez, map_smul, ← pow_mul, ew]
    rw [pow_succ p n, pow_mul]
    have tel := Finset.sum_range_sub (fun i => ((F^(p^n))^i) y) p
    simp only [step, pow_zero, one_apply_eq_self] at tel
    rw [← tel, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, ← Finset.smul_sum, ← Nat.cast_smul_eq_nsmul ℤ_[p],
      ← smul_add, ← mul_smul, ← pow_succ]
end Q473Plus.Exact
namespace Q473Plus.Exact
open Q473Plus.Lie
theorem scale_power {p N : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module ℤ_[p] V]
    (b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (X : Set V)
    (h : ∀ x ∈ X, ∀ y ∈ Submodule.span ℤ_[p] X,
      (p : ℤ_[p])^(2*N) • b x y ∈ Submodule.span ℤ_[p] X) :
    let L := scaled (p : ℤ_[p]) (2*N+12) (Submodule.span ℤ_[p] X)
    ∀ x ∈ L, ∀ y ∈ L, b x y ∈ scaled (p : ℤ_[p]) 12 L := by
  intro L
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have le : Submodule.span ℤ_[p] X ≤ (Submodule.span ℤ_[p] X).comap
      ((p : ℤ_[p])^(2*N) • b.flip y) :=
    Submodule.span_le.mpr fun z hz => h z hz y hy
  have mem : (p : ℤ_[p])^(2*N) • b x y ∈ Submodule.span ℤ_[p] X := le hx
  refine ⟨_, ⟨_, mem, rfl⟩, ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  simp only [← mul_smul, ← pow_add]
  congr 2
  omega
end Q473Plus.Exact
namespace Q473Plus.Exact
open Filter Topology NormedSpace Module
variable {p : ℕ} [Fact p.Prime] {A V : Type*} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [CompleteSpace A] [Ring V] [Algebra ℤ_[p] V]
    [Module.Free ℤ_[p] V] [Module.Finite ℤ_[p] V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℤ_[p] V]
theorem adjoint_bound (ι : V →+* A) (ct : Continuous ι) (inj : Function.Injective ι)
    (N : ℕ) (rank : finrank ℤ_[p] V ≤ N)
    (u v x : V) (uv : u*v = 1) (cong : ∃ a : V, u-1 = (p : ℤ_[p])^2 • a)
    (hx : ι x ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius) (ex : exp (ι x) = ι u)
    (M : Submodule ℤ_[p] V) (stable : ∀ z ∈ M, u*z*v ∈ M) (y : V) (hy : y ∈ M) :
    (p : ℤ_[p])^(2*N) • (x*y-y*x) ∈ M := by
  obtain ⟨a,ha⟩ := cong
  let F : Module.End ℤ_[p] V := {
    toFun := fun z => u*z*v
    map_add' := by intros; rw [mul_add,add_mul]
    map_smul' := by intros; simp }
  let S : Module.End ℤ_[p] V := {
    toFun := fun z => (a*z-z*a)*v
    map_add' := by intros; simp only [mul_add,add_mul,sub_mul]; abel
    map_smul' := by intros; simp [← smul_sub] }
  have diff (z : V) : F z-z = (p : ℤ_[p])^2 • S z := by
    change u*z*v-z = (p : ℤ_[p])^2 • ((a*z-z*a)*v)
    rw [← smul_mul_assoc,smul_sub,← smul_mul_assoc,← mul_smul_comm,← ha,
      sub_mul u 1,mul_sub,one_mul,mul_one,sub_sub_sub_cancel_right,sub_mul,mul_assoc z,uv,mul_one]
  obtain ⟨L,ml,sl,lm⟩ := enlarged_stable (p : ℤ_[p]) S M N rank
    (fun z hz => by rw [← diff]; exact M.sub_mem (stable _ hz) hz)
  have step (z : V) (hz : z ∈ L) : ∃ w ∈ L, F z-z = (p : ℤ_[p]) • w :=
    ⟨_,L.smul_mem (p : ℤ_[p]) (sl z hz),by rw [diff,sq,mul_smul]⟩
  have it (k : ℕ) : (F^k) y = u^k*y*v^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' F,mul_apply_eq_comp,ih,pow_succ' u,pow_succ v]
      change u*(u^k*y*v^k)*v = _
      simp only [mul_assoc]
  have hn : -(ι x) ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius := by
    simpa only [Metric.mem_eball,edist_dist,dist_zero_right,norm_neg] using hx
  have neg : exp (-(ι x)) = ι v := by
    calc
      _ = exp (-(ι x)) * (ι u * ι v) := by rw [← map_mul,uv,map_one,mul_one]
      _ = ι v := by rw [← mul_assoc,← ex,← exp_add_of_commute_of_mem_ball
                         (Commute.refl (ι x)).neg_left hn hx,neg_add_cancel,exp_zero,one_mul]
  have hr : 0 < (expSeries ℚ_[p] A).radius := lt_of_le_of_lt bot_le (Metric.mem_eball.mp hx)
  have ht : Tendsto (fun n : ℕ => exp (-(ι x)) ^ (p^n)) atTop (𝓝 (1 : A)) := by
    have h := (Q473Plus.Cad.exp_strict hr).continuousAt.tendsto
    have t : Tendsto (fun n : ℕ => (p : ℚ_[p])^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
    have w := t.smul_const (-(ι x))
    rw [zero_smul] at w
    simpa only [Function.comp_def,exp_zero,← padicExpPower hn,Nat.cast_pow] using h.comp w
  have l := (((padicLogLimit hx).mul_const (ι y)).sub ((padicLogLimit hx).const_mul (ι y))).mul ht
  rw [mul_one] at l
  have mp (n : ℕ) (z : V) : ι ((p : ℤ_[p])^n • z) = (p : ℚ_[p])^n • ι z := by
    rw [← Nat.cast_pow,← Nat.cast_pow,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,map_nsmul]
  have cl := ((Submodule.isCompact_of_fg (IsNoetherian.noetherian M)).image ct).isClosed
  suffices ι ((p : ℤ_[p])^(2*N) • (x*y-y*x)) ∈ ι '' (M : Set V) by
    obtain ⟨z,hz,eq⟩ := this
    exact inj eq ▸ (show z ∈ M from hz)
  rw [mp,map_sub,map_mul,map_mul]
  apply cl.mem_of_tendsto (l.const_smul ((p : ℚ_[p])^(2*N)))
  refine Eventually.of_forall fun n => ?_
  simp only [smul_mul_assoc,mul_smul_comm,← smul_sub]
  rw [sub_mul _ 1 (ι y),mul_sub (ι y) _ 1,mul_one,one_mul,sub_sub_sub_cancel_right,
    sub_mul,mul_assoc (ι y),ex,neg]
  have cancel (k : ℕ) : ι u ^ k * ι v ^ k = 1 := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,pow_succ' (ι v),mul_assoc,← mul_assoc (ι u),← map_mul,uv,map_one,one_mul,ih]
  rw [cancel,mul_one,← map_pow,← map_pow,← map_mul,← map_mul,← map_sub,← it]
  obtain ⟨z,hz,eq⟩ := iterate_growth F L step n y (ml hy)
  refine ⟨_,lm _ (L.smul_mem (p : ℤ_[p]) hz),?_⟩
  rw [eq,mp,mp,pow_succ,mul_smul,inv_smul_smul₀ (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℚ_[p]) ≠ 0))]
  simp only [Nat.cast_smul_eq_nsmul,map_nsmul]
open Q473Plus.Lie
theorem log_lattice_power {G : Type*} [Group G]
    (ι : V →+* A) (ct : Continuous ι) (inj : Function.Injective ι)
    (N : ℕ) (rank : finrank ℤ_[p] V ≤ N)
    (a : G →* V) (X : G → V)
    (cong : ∀ g, ∃ b : V, a g-1 = (p : ℤ_[p])^2 • b)
    (hx : ∀ g, ι (X g) ∈ Metric.eball (0 : A) (expSeries ℚ_[p] A).radius)
    (ex : ∀ g, exp (ι (X g)) = ι (a g))
    (b : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (br : ∀ x y, b x y = x*y-y*x) :
    let L := scaled (p : ℤ_[p]) (2*N+12) (Submodule.span ℤ_[p] (Set.range X))
    ∀ x ∈ L, ∀ y ∈ L, b x y ∈ scaled (p : ℤ_[p]) 12 L := by
  apply scale_power
  rintro _ ⟨g,rfl⟩ y hy
  rw [br]
  refine adjoint_bound ι ct inj N rank (a g) (a g⁻¹) (X g)
    (by rw [← map_mul,mul_inv_cancel,map_one]) (cong g) (hx g) (ex g) _ ?_ y hy
  intro z hz
  induction hz using Submodule.span_induction with
  | zero => simp
  | add x y _ _ h k => rw [mul_add,add_mul]; exact Submodule.add_mem _ h k
  | smul c x _ h => rw [mul_smul_comm,smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | mem z hz =>
    obtain ⟨w,rfl⟩ := hz
    apply Submodule.subset_span
    refine ⟨g*w*g⁻¹,inj ?_⟩
    have e : ι (a g) * exp (ι (X w)) = exp (ι (X (g*w*g⁻¹))) * ι (a g) := by
      rw [ex,ex,← map_mul,← map_mul,← map_mul,← map_mul,inv_mul_cancel_right]
    rw [map_mul,map_mul,log_intertwine (hx w) (hx _) e,mul_assoc (ι (X (g*w*g⁻¹))),← map_mul (ι) (a g),
      ← map_mul a,mul_inv_cancel,map_one,map_one,mul_one]
end Q473Plus.Exact
namespace Q473Plus.Exact
open Q473Plus.Lie NormedSpace Module
theorem matrix_log_lattice_power {p m : ℕ} [Fact p.Prime] {T : Type*}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    (ι : Mat m p →+* T) (ct : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat m p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
      (expSeries ℚ_[p] T).radius)
    (U : Subgroup (Mat m p)ˣ) (X : U → Mat m p)
    (cong : ∀ g : U, ∃ b : Mat m p, g.val.val-1 = (p : ℤ_[p])^2 • b)
    (div : ∀ g : U, ∃ b : Mat m p, X g = (p : ℤ_[p])^2 • b)
    (ex : ∀ g : U, exp (ι (X g)) = ι g.val.val) :
    let L := scaled (p : ℤ_[p]) (2*m^2+12) (Submodule.span ℤ_[p] (Set.range X))
    ∀ x ∈ L, ∀ y ∈ L, x*y-y*x ∈ scaled (p : ℤ_[p]) 12 L := by
  have rank : finrank ℤ_[p] (Mat m p) ≤ m^2 := by
    simp [Mat,Module.finrank_matrix,sq]
  have hx (g : U) : ι (X g) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
    obtain ⟨b,hb⟩ := div g
    rw [hb]
    exact small b
  exact log_lattice_power ι ct inj _ rank ((Units.coeHom (Mat m p)).comp U.subtype) X
    cong hx ex (Words.matrixBracket ℤ_[p] m) (fun _ _ => rfl)
end Q473Plus.Exact
