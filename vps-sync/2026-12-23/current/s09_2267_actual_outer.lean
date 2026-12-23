import Mathlib
namespace ActualExclusion17671

section

namespace Q473.CE74

/-- Over the extended field, normalize a trace pairing witness inside E. -/
theorem trace_one_of_rank_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V]
    (E : Subalgebra K (Module.End K V))
    (nd : ∀ a : E, (∀ b : E, LinearMap.trace K V
      ((a : Module.End K V) * (b : Module.End K V)) = 0) → a = 0)
    (x : E) (hx : Module.finrank K (LinearMap.range (x : Module.End K V)) = 1) :
    ∃ y : E, LinearMap.trace K V
      ((x : Module.End K V) * (y : Module.End K V)) = 1 := by
  have h : ¬ ∀ b : E, LinearMap.trace K V
      ((x : Module.End K V) * (b : Module.End K V)) = 0 := by
    intro hz
    have he := nd x hz
    have hzero : (x : Module.End K V) = 0 := by simpa using congrArg (fun a : E => (a : Module.End K V)) he
    have hr : LinearMap.range (x : Module.End K V) = ⊥ :=
      LinearMap.range_eq_bot.mpr hzero
    rw [hr] at hx
    simp at hx
  obtain ⟨b, hb⟩ := not_forall.mp h
  let c := LinearMap.trace K V ((x : Module.End K V) * (b : Module.End K V))
  refine ⟨c⁻¹ • b, ?_⟩
  change LinearMap.trace K V ((x : Module.End K V) *
    (c⁻¹ • (b : Module.End K V))) = 1
  rw [mul_smul_comm, map_smul, smul_eq_mul]
  exact inv_mul_cancel₀ hb

end Q473.CE74
end

section

namespace Q473.TraceExtend17641
open scoped TensorProduct

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (L : Type*) [Field L] [Algebra K L]

theorem actual_adjoin (E : Subalgebra K (Module.End K V))
    (e : Module.Basis I K E) :
    (Algebra.adjoin L (Set.range fun a : E => (a : Module.End K V).baseChange L)).toSubmodule =
      Submodule.span L (Set.range fun i => (e i : Module.End K V).baseChange L) := by
  let F : E →ₗ[K] Module.End L (L ⊗[K] V) :=
    (LinearMap.baseChangeHom K L V V).comp E.val.toLinearMap
  let M : Submonoid (Module.End L (L ⊗[K] V)) :=
    { carrier := Set.range F
      one_mem' := by
        refine ⟨1, ?_⟩
        change (1 : Module.End K V).baseChange L = 1
        rw [LinearMap.baseChange_one]
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        refine ⟨a * b, ?_⟩
        exact LinearMap.baseChange_mul (A := L) (a : Module.End K V) (b : Module.End K V) }
  let S := Submodule.span L (Set.range fun i => F (e i))
  have hgen : ∀ a : E, F a ∈ S := by
    have hle : Submodule.span K (Set.range e) ≤
        (S.restrictScalars K).comap F := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change F (e i) ∈ S
      exact Submodule.subset_span ⟨i, rfl⟩
    rw [e.span_eq] at hle
    intro a
    exact hle (Submodule.mem_top : a ∈ (⊤ : Submodule K E))
  change (Algebra.adjoin L (M : Set (Module.End L (L ⊗[K] V)))).toSubmodule = S
  rw [Algebra.adjoin_eq_span, M.closure_eq]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact hgen a
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span (show F (e i) ∈ M from ⟨e i, rfl⟩)

end Q473.TraceExtend17641
end

section

namespace Q473.ActualDual17641
open scoped TensorProduct
open Module

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype I] [DecidableEq I]
  (L : Type*) [Field L] [Algebra K L]
  {E : Subalgebra K (Module.End K V)} (e : Basis I K E) (d : I → E)
  (dual : ∀ i j, LinearMap.trace K V ((e i).val * (d j).val) =
    if i = j then 1 else 0)

include dual in
theorem pairing (i j : I) :
    LinearMap.trace L (L ⊗[K] V) ((e i).val.baseChange L * (d j).val.baseChange L) =
      if i = j then 1 else 0 := by
  have prod : (e i).val.baseChange L * (d j).val.baseChange L =
      ((e i).val * (d j).val).baseChange L := by rw [LinearMap.baseChange_mul]
  rw [prod, LinearMap.trace_baseChange, dual]
  split <;> simp

private theorem trace_indep {F B J : Type*} [Field F] [Ring B] [Algebra F B]
    [Fintype J] [DecidableEq J] (t : B →ₗ[F] F) (x y : J → B)
    (h : ∀ i j, t (x i * y j) = if i = j then 1 else 0) :
    LinearIndependent F x := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  have hz := congrArg (fun b : B => t (b * y j)) hc
  simpa [Finset.sum_mul, smul_mul_assoc, h] using hz

include dual in
theorem independent :
    LinearIndependent L (fun i => (e i).val.baseChange L) := by
  exact trace_indep (LinearMap.trace L (L ⊗[K] V))
    (fun i => (e i).val.baseChange L) (fun j => (d j).val.baseChange L)
    (pairing L e d dual)

noncomputable def extendedBasis :
    Basis I L (Submodule.span L (Set.range fun i => (e i).val.baseChange L)) :=
  Basis.span (independent L e d dual)

include dual in
theorem extendedBasis_val (i : I) :
    (extendedBasis L e d dual i).val = (e i).val.baseChange L := by
  simp [extendedBasis, Basis.span_apply]

theorem dual_mem (j : I) :
    (d j).val.baseChange L ∈
      Submodule.span L (Set.range fun i => (e i).val.baseChange L) := by
  have h : ∑ i, e.repr (d j) i • (e i).val = (d j).val := by
    have hh := congrArg E.val (e.sum_repr (d j))
    simp only [map_sum, map_smul] at hh
    exact hh
  refine (Submodule.mem_span_range_iff_exists_fun L).mpr
    ⟨fun i => algebraMap K L (e.repr (d j) i), ?_⟩
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a v =>
    conv_rhs => rw [← h]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
      TensorProduct.tmul_sum, IsScalarTower.algebraMap_smul L, TensorProduct.tmul_smul]

end Q473.ActualDual17641
end

section

namespace Q473.TraceExtend17641
open scoped TensorProduct

variable {K L V I : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype I] [DecidableEq I]

theorem product_change (f g : Module.End K V) :
    f.baseChange L * g.baseChange L = (f * g).baseChange L := by
  rw [LinearMap.baseChange_mul]

theorem trace_extend (e d : I → Module.End K V)
    (hd : ∀ j, d j ∈ Submodule.span K (Set.range e))
    (dual : ∀ i j, LinearMap.trace K V (e i * d j) = if i = j then 1 else 0)
    (x : Module.End L (L ⊗[K] V))
    (hx : x ∈ Submodule.span L (Set.range fun i => (e i).baseChange L))
    (ann : ∀ b ∈ Submodule.span L (Set.range fun i => (e i).baseChange L),
      LinearMap.trace L (L ⊗[K] V) (x * b) = 0) : x = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hx
  have vanish (k : I) :
      ∑ i, c i * algebraMap K L (LinearMap.trace K V (e i * e k)) = 0 := by
    have h := ann ((e k).baseChange L) (Submodule.subset_span ⟨k, rfl⟩)
    simpa only [Finset.sum_mul, smul_mul_assoc, product_change, map_sum,
      map_smul, LinearMap.trace_baseChange, smul_eq_mul] using h
  have zero (j : I) : c j = 0 := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hd j)
    calc
      c j = ∑ i, c i * algebraMap K L (LinearMap.trace K V (e i * d j)) := by
        simp [dual, apply_ite]
      _ = ∑ i, ∑ k, algebraMap K L (a k) *
          (c i * algebraMap K L (LinearMap.trace K V (e i * e k))) := by
        rw [← ha]
        simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, map_mul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = 0 := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum, vanish, mul_zero, Finset.sum_const_zero]
  simp [zero]

end Q473.TraceExtend17641
end

section

namespace Q473.Dual17670

theorem reconstruct {k A ι : Type*} [Field k] [Ring A] [Algebra k A]
    [Fintype ι] [DecidableEq ι]
    (tr : A →ₗ[k] k) (cyc : ∀ a b, tr (a * b) = tr (b * a))
    (e : Module.Basis ι k A) (d : ι → A)
    (dual : ∀ i j, tr (e i * d j) = if i = j then 1 else 0) (x : A) :
    (∑ i, tr (x * d i) • e i) = x ∧ (∑ i, tr (e i * x) • d i) = x := by
  have coord (y : A) (j : ι) : tr (y * d j) = e.repr y j := by
    calc
      tr (y * d j) = tr ((∑ i, e.repr y i • e i) * d j) := by
        rw [e.sum_repr]
      _ = e.repr y j := by
        simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, dual]
        simp [mul_ite]
  have first (y : A) : (∑ i, tr (y * d i) • e i) = y := by
    simp_rw [coord]
    exact e.sum_repr y
  refine ⟨first x, ?_⟩
  apply e.repr.injective
  ext j
  rw [← coord, ← coord]
  calc
    _ = ∑ i, tr (e i * x) * tr (d i * d j) := by
      simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
    _ = tr ((∑ i, tr (d j * d i) • e i) * x) := by
      simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [cyc (d i) (d j), mul_comm]
    _ = tr (x * d j) := by rw [first, cyc]

end Q473.Dual17670

-- K can be the extended field. The two reconstruction identities express
-- trace duality in the two orders, including nondegeneracy.
theorem traceDualExchange17670
    {K A B ι : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    [Fintype ι] (tr : A →ₗ[K] K) (cyc : ∀ x y, tr (x * y) = tr (y * x))
    (T : A →ₗ[K] A →ₗ[K] B)
    (tm : ∀ a b c d, T a b * T c d = T (a * c) (b * d))
    (e d : ι → A)
    (left : ∀ x, ∑ i, tr (x * d i) • e i = x)
    (right : ∀ x, ∑ i, tr (x * e i) • d i = x)
    (S : B) (hs : S = ∑ i, T (e i) (d i)) (a : A) :
    T a 1 * S = S * T 1 a ∧ T 1 a * S = S * T a 1 := by
  have expand (x y : A) :
      T x y = ∑ j, tr (x * d j) • T (e j) y := by
    have h := congrArg (fun z : A => T z y) (left x)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at h
    exact h.symm
  rw [hs]
  simp only [Finset.mul_sum, Finset.sum_mul, tm, one_mul, mul_one]
  constructor
  · calc
      _ = ∑ i, ∑ j, tr (a * e i * d j) • T (e j) (d i) :=
        Finset.sum_congr rfl fun i _ => expand (a * e i) (d i)
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h := congrArg (T (e j)) (right (d j * a))
        rw [map_sum] at h
        simp only [map_smul] at h
        refine Eq.trans ?_ h
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [cyc (a * e i) (d j), ← mul_assoc]
  · symm
    calc
      _ = ∑ i, ∑ j, tr (e i * a * d j) • T (e j) (d i) :=
        Finset.sum_congr rfl fun i _ => expand (e i * a) (d i)
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h := congrArg (T (e j)) (right (a * d j))
        rw [map_sum] at h
        simp only [map_smul] at h
        refine Eq.trans ?_ h
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc (e i), cyc (e i) (a * d j)]

namespace Q473.Actual17670
open scoped TensorProduct
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  (E : Subalgebra K (Module.End K V))

private theorem onPure {f g : Module.End K (V ⊗[K] V)}
    (h : ∀ x y : V, f (x ⊗ₜ[K] y) = g (x ⊗ₜ[K] y)) : f = g := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul x y => exact h x y
  | add x y hx hy => rw [map_add, map_add, hx, hy]

noncomputable def T : E →ₗ[K] E →ₗ[K] Module.End K (V ⊗[K] V) :=
  LinearMap.mk₂ K (fun a b : E => TensorProduct.map a.val b.val)
    (by
      intro a b c
      apply onPure
      intro x y
      rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul]
      change (a.val x + b.val x) ⊗ₜ[K] c.val y = _
      rw [TensorProduct.add_tmul])
    (by
      intro r a b
      apply onPure
      intro x y
      rw [LinearMap.smul_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]
      change (r • a.val x) ⊗ₜ[K] b.val y = r • (a.val x ⊗ₜ[K] b.val y)
      rw [TensorProduct.smul_tmul'])
    (by
      intro a b c
      apply onPure
      intro x y
      rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul]
      change a.val x ⊗ₜ[K] (b.val y + c.val y) = _
      rw [TensorProduct.tmul_add])
    (by
      intro r a b
      apply onPure
      intro x y
      rw [LinearMap.smul_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]
      change a.val x ⊗ₜ[K] (r • b.val y) = r • (a.val x ⊗ₜ[K] b.val y)
      rw [TensorProduct.tmul_smul])

theorem tm (a b c d : E) : T E a b * T E c d = T E (a * c) (b * d) := by
  apply onPure
  intro x y
  change TensorProduct.map a.val b.val (TensorProduct.map c.val d.val (x ⊗ₜ[K] y)) =
    TensorProduct.map (a * c).val (b * d).val (x ⊗ₜ[K] y)
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul]
  rfl

variable [FiniteDimensional K V] [Fintype ι] [DecidableEq ι]

theorem actual_exchange (e : Module.Basis ι K E) (d : ι → E)
    (dual : ∀ i j, LinearMap.trace K V ((e i).val * (d j).val) =
      if i = j then 1 else 0) :
    let S := ∑ i, TensorProduct.map (e i).val (d i).val
    ∀ a : E,
      TensorProduct.map a.val (1 : Module.End K V) * S =
        S * TensorProduct.map (1 : Module.End K V) a.val ∧
      TensorProduct.map (1 : Module.End K V) a.val * S =
        S * TensorProduct.map a.val (1 : Module.End K V) := by
  let tr : E →ₗ[K] K := (LinearMap.trace K V).comp E.val.toLinearMap
  have cyc (x y : E) : tr (x * y) = tr (y * x) :=
    LinearMap.trace_mul_comm K x.val y.val
  have recov := Q473.Dual17670.reconstruct tr cyc e d dual
  have right (x : E) : ∑ i, tr (x * e i) • d i = x := by
    exact (Finset.sum_congr rfl (fun i _ => congrArg (fun r : K => r • d i)
      (cyc x (e i)))).trans (recov x).2
  intro S a
  exact traceDualExchange17670 tr cyc (T E) (tm E) e d (fun x => (recov x).1)
    right S rfl a

end Q473.Actual17670
end

section

namespace Q473.Contraction17671
open scoped TensorProduct

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]

theorem tt (a b : Module.End K V) :
    LinearMap.trace K (V ⊗[K] V) (TensorProduct.map a b) =
      LinearMap.trace K V a * LinearMap.trace K V b :=
  LinearMap.trace_tensorProduct' a b

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Subalgebra K (Module.End K V))

noncomputable def tr : E →ₗ[K] K :=
  (LinearMap.trace K V).comp E.val.toLinearMap

theorem reconstruct (e : Module.Basis ι K E) (d : ι → E)
    (dual : ∀ i j, tr E (e i * d j) = if i = j then 1 else 0) (x : E) :
    (∑ i, tr E (x * d i) • e i) = x := by
  have coord (j : ι) : tr E (x * d j) = e.repr x j := by
    calc
      tr E (x * d j) = tr E ((∑ i, e.repr x i • e i) * d j) := by rw [e.sum_repr]
      _ = e.repr x j := by
        simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, dual]
        simp [mul_ite]
  simp_rw [coord]
  exact e.sum_repr x

theorem contraction (e : Module.Basis ι K E) (d : ι → E)
    (dual : ∀ i j, tr E (e i * d j) = if i = j then 1 else 0)
    (p : E) (hp : p * p = p) (ht : tr E p = 1) :
    let S := ∑ i, TensorProduct.map (e i).val (d i).val
    LinearMap.trace K (V ⊗[K] V) (TensorProduct.map p.val p.val * S) =
      LinearMap.trace K V (p.val * p.val) ∧ LinearMap.trace K V (p.val * p.val) = 1 := by
  intro S
  have h := congrArg (fun x : E => tr E (p * x)) (reconstruct E e d dual p)
  change tr E (p * ∑ i, tr E (p * d i) • e i) = tr E (p * p) at h
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul] at h
  constructor
  · unfold S
    rw [Finset.mul_sum, map_sum]
    refine Eq.trans (Finset.sum_congr rfl ?_) h
    intro i _
    rw [← TensorProduct.map_mul, tt]
    exact mul_comm (tr E (p * e i)) (tr E (p * d i))
  · change tr E (p * p) = 1
    rw [hp, ht]

end Q473.Contraction17671

end

section

namespace Q473.CE74.PolyCoeff17671
open Polynomial

theorem support_sums {K B : Type*} [Field K] [Ring B] [Algebra K B]
    (S : B) (g : ℕ) :
    let F : K[X] := X * ∏ m ∈ Finset.Icc 2 (2 * g), (((m : K[X]) * X) ^ 2 - 1)
    aeval S F = 0 → F.eval 1 ≠ 0 →
      (∑ n ∈ F.support, F.coeff n • S ^ n = 0) ∧
      (∑ n ∈ F.support, F.coeff n ≠ 0) := by
  intro F hz hn
  constructor
  · simpa only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum,
      Polynomial.sum_def, Algebra.smul_def] using hz
  · simpa only [Polynomial.eval_eq_sum, Polynomial.sum_def, one_pow, mul_one] using hn

end Q473.CE74.PolyCoeff17671
end

section

namespace Q473.CE74.Swap17671
open scoped TensorProduct
open Polynomial
noncomputable section

variable {K : Type*} [Field K] (L : Type*) [Field L] [Algebra K L]
    {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι]

def squareEquiv (K V : Type*) [Field K] [Algebra K L] [AddCommGroup V] [Module K V] :
    L ⊗[K] (V ⊗[K] V) ≃ₗ[L] (L ⊗[K] V) ⊗[L] (L ⊗[K] V) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange K L V V

theorem square_tmul (a : L) (x y : V) :
    squareEquiv L K V (a ⊗ₜ[K] (x ⊗ₜ[K] y)) =
      (a ⊗ₜ[K] x) ⊗ₜ[L] ((1 : L) ⊗ₜ[K] y) := rfl

def S (e d : ι → Module.End K V) : Module.End K (V ⊗[K] V) :=
  ∑ i, TensorProduct.map (e i) (d i)

def SL (e d : ι → Module.End K V) :
    Module.End L ((L ⊗[K] V) ⊗[L] (L ⊗[K] V)) :=
  ∑ i, TensorProduct.map ((e i).baseChange L) ((d i).baseChange L)

theorem intertwine (e d : ι → Module.End K V) (z : L ⊗[K] (V ⊗[K] V)) :
    squareEquiv L K V ((S e d).baseChange L z) = SL L e d (squareEquiv L K V z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a t =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul x y =>
      simp only [S, SL, LinearMap.baseChange_tmul, LinearMap.sum_apply, TensorProduct.map_tmul,
        TensorProduct.tmul_sum, map_sum, square_tmul]

theorem conjugate (e d : ι → Module.End K V) :
    (squareEquiv L K V).conjAlgEquiv L ((S e d).baseChange L) = SL L e d := by
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := (squareEquiv L K V).surjective y
  rw [LinearEquiv.conjAlgEquiv_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact intertwine L e d z

theorem transport (e d : ι → Module.End K V) (P : K[X]) (h : aeval (S e d) P = 0) :
    aeval (SL L e d) (P.map (algebraMap K L)) = 0 := by
  have hb : aeval ((S e d).baseChange L) (P.map (algebraMap K L)) = 0 := by
    rw [aeval_map_algebraMap]
    change aeval (Module.End.baseChangeHom K L (V ⊗[K] V) (S e d)) P = 0
    rw [aeval_algHom_apply, h, map_zero]
  rw [← conjugate L e d, aeval_algHom_apply, hb, map_zero]

def F (k : Type*) [Field k] (g : ℕ) : k[X] :=
  X * ∏ m ∈ Finset.Icc 2 (2 * g), (((m : k[X]) * X) ^ 2 - 1)

theorem map_F (g : ℕ) : (F K g).map (algebraMap K L) = F L g := by
  simp only [F, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_natCast, Polynomial.map_one]

theorem annihilator (e d : ι → Module.End K V) (g : ℕ) (h : aeval (S e d) (F K g) = 0) :
    aeval (SL L e d) (F L g) = 0 := by
  simpa only [map_F] using transport L e d (F K g) h

end
end Q473.CE74.Swap17671
end

section

namespace Q473.CE74.Swap17671EvalOne
open Polynomial
noncomputable section

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

def F (k : Type*) [Field k] (g : ℕ) : k[X] :=
  X * ∏ m ∈ Finset.Icc 2 (2 * g), (((m : k[X]) * X) ^ 2 - 1)

theorem map_F (g : ℕ) : (F K g).map (algebraMap K L) = F L g := by
  simp only [F, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_prod,
    Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_natCast, Polynomial.map_one]

theorem eval_one (g : ℕ) :
    algebraMap K L ((F K g).eval 1) = (F L g).eval 1 := by
  rw [← Polynomial.eval_map_apply, map_one, map_F]

theorem eval_one_ne_zero (g : ℕ) (h : (F K g).eval 1 ≠ 0) :
    (F L g).eval 1 ≠ 0 := by
  rw [← eval_one K L g]
  intro hz
  apply h
  apply (algebraMap K L).injective
  rw [map_zero, hz]


end
end Q473.CE74.Swap17671EvalOne
end

section

namespace Q473.CE74
open Module LinearMap Submodule
open scoped TensorProduct

/-- The scalar corner only needs rank one, even before using idempotence. -/
theorem s06_17671_tensor_corner {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (p : Module.End K V)
    (hp : finrank K (LinearMap.range p) = 1)
    (b : Module.End K (V ⊗[K] V)) :
    ∃ k : K, TensorProduct.map p p * b * TensorProduct.map p p =
      k • TensorProduct.map p p := by
  obtain ⟨u, _, hall⟩ := finrank_eq_one_iff'.mp hp
  let v : V := u.val
  have line (w : V) : ∃ a : K, a • v = p w := by
    obtain ⟨a, ha⟩ := hall (p.rangeRestrict w)
    exact ⟨a, congrArg Subtype.val ha⟩
  let P : Module.End K (V ⊗[K] V) := TensorProduct.map p p
  have image (z : V ⊗[K] V) : ∃ a : K, P z = a • (v ⊗ₜ[K] v) := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero, zero_smul]⟩
    | add z w hz hw =>
      obtain ⟨a, ha⟩ := hz
      obtain ⟨d, hd⟩ := hw
      exact ⟨a + d, by rw [map_add, ha, hd, add_smul]⟩
    | tmul z w =>
      obtain ⟨a, ha⟩ := line z
      obtain ⟨d, hd⟩ := line w
      refine ⟨a * d, ?_⟩
      change TensorProduct.map p p (z ⊗ₜ[K] w) = _
      rw [TensorProduct.map_tmul, ← ha, ← hd, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', smul_smul, mul_comm d a]
  obtain ⟨k, hk⟩ := image (b (v ⊗ₜ[K] v))
  refine ⟨k, LinearMap.ext fun z => ?_⟩
  change P (b (P z)) = k • P z
  obtain ⟨a, ha⟩ := image z
  rw [ha, map_smul, map_smul, hk, smul_comm a k]

end Q473.CE74
end

section

open Module LinearMap Submodule

theorem s06_17641_conditional {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (x y : Module.End K V)
    (hx : finrank K (LinearMap.range x) = 1)
    (ht : LinearMap.trace K V (x * y) = 1) :
    (∃ (v : V) (f : V →ₗ[K] K), x = f.smulRight v) ∧
    (x * y) ^ 2 = x * y ∧ x * y ≠ 0 ∧
    finrank K (LinearMap.range (x * y)) = 1 := by
  obtain ⟨u, hu, hall⟩ := finrank_eq_one_iff'.mp hx
  let v : V := u.val
  have hv : v ≠ 0 := fun h => hu (Subtype.ext h)
  have hmul (w : V) : ∃ a : K, a • v = x w := by
    obtain ⟨a, ha⟩ := hall (x.rangeRestrict w)
    exact ⟨a, congrArg Subtype.val ha⟩
  choose c hc using hmul
  let f : V →ₗ[K] K :=
    { toFun := c
      map_add' := by
        intro a b
        apply smul_left_injective K hv
        change c (a + b) • v = (c a + c b) • v
        rw [add_smul, hc, hc, hc, map_add]
      map_smul' := by
        intro r a
        apply smul_left_injective K hv
        change c (r • a) • v = (r * c a) • v
        rw [mul_smul, hc, hc, map_smul] }
  have hf (w : V) : f w • v = x w := hc w
  refine ⟨⟨v, f, LinearMap.ext fun w => (hf w).symm⟩, ?_⟩
  let g := f.comp y
  have he : x * y = g.smulRight v := LinearMap.ext fun w => (hf (y w)).symm
  rw [he, LinearMap.trace_smulRight] at ht
  rw [he]
  have hfix : g.smulRight v v = v := by simp [ht]
  refine ⟨?_, ?_, ?_⟩
  · rw [pow_two]
    apply LinearMap.ext
    intro w
    change g.smulRight v (g w • v) = g w • v
    rw [map_smul, hfix]
  · intro hz
    rw [hz] at hfix
    exact hv hfix.symm
  · have hr : LinearMap.range (g.smulRight v) = Submodule.span K {v} := by
      apply le_antisymm
      · rintro _ ⟨w, rfl⟩
        exact Submodule.mem_span_singleton.mpr ⟨g w, rfl⟩
      · apply Submodule.span_le.mpr
        intro w hw
        obtain rfl : w = v := Set.mem_singleton_iff.mp hw
        exact ⟨v, hfix⟩
    rw [hr, finrank_span_singleton hv]
end

section

-- K may already be the extension field. T is the tensor action.
theorem contractedExclusion
    {K A B : Type*} [Field K] [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    (tr : A →ₗ[K] K) (τ : B →ₗ[K] K)
    (T : A → A → B)
    (tm : ∀ a b c d, T a b * T c d = T (a * c) (b * d))
    (tt : ∀ a b, τ (T a b) = tr a * tr b)
    (p : A) (hp : p * p = p) (ht : tr p = 1)
    (rank : ∀ b, ∃ k : K, T p p * b * T p p = k • T p p)
    (S : B) (htrace : τ (T p p * S) = 1)
    (hl : T p 1 * S = S * T 1 p) (hr : T 1 p * S = S * T p 1)
    (s : Finset ℕ) (c : ℕ → K)
    (hz : ∑ n ∈ s, c n • S ^ n = 0) (hne : ∑ n ∈ s, c n ≠ 0) : False := by
  let P := T p p
  have hid : P * P = P := by simp only [P, tm, hp]
  have htP : τ P = 1 := by simp [P, tt, ht]
  have hcomm : P * S = S * P := by
    have hfac : P = T p 1 * T 1 p := by simp [P, tm]
    calc
      P * S = T p 1 * (T 1 p * S) := by rw [hfac, mul_assoc]
      _ = S * (T 1 p * T p 1) := by rw [hr, ← mul_assoc, hl, mul_assoc]
      _ = S * P := by simp [P, tm]
  change τ (P * S) = 1 at htrace
  obtain ⟨k, hk⟩ := rank S
  change P * S * P = k • P at hk
  rw [hcomm, mul_assoc, hid] at hk
  have hk1 : k = 1 := by
    rw [hcomm, hk, map_smul, htP, smul_eq_mul, mul_one] at htrace
    exact htrace
  rw [hk1, one_smul] at hk
  have hpow (n : ℕ) : S ^ n * P = P := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, hk, ih]
  have h := congrArg (fun x : B => τ (x * P)) hz
  simp only [Finset.sum_mul, smul_mul_assoc, hpow, map_sum, map_smul, htP,
    smul_eq_mul, mul_one, zero_mul, map_zero] at h
  exact hne h
end

open scoped TensorProduct
open Polynomial Q473.CE74 Q473.CE74.Swap17671 Q473.Contraction17671
noncomputable section

section
variable {k W I : Type*} [Field k] [AddCommGroup W] [Module k W]
  [FiniteDimensional k W] [Fintype I] [DecidableEq I]
  (A : Subalgebra k (Module.End k W)) (s : Module.End k (W ⊗[k] W))

def exchanges (a : A) : Prop :=
  TensorProduct.map a.val (1 : Module.End k W) * s =
    s * TensorProduct.map (1 : Module.End k W) a.val ∧
  TensorProduct.map (1 : Module.End k W) a.val * s =
    s * TensorProduct.map a.val (1 : Module.End k W)

def normalized (x : A) : Prop :=
  ∃ y p : A, p = x * y ∧ LinearMap.trace k W p.val = 1 ∧ p * p = p ∧
    p ≠ 0 ∧ Module.finrank k (LinearMap.range p.val) = 1 ∧ exchanges A s p ∧
    LinearMap.trace k (W ⊗[k] W) (TensorProduct.map p.val p.val * s) = 1

theorem forward (b : Module.Basis I k A) (u : I → A)
    (hd : ∀ i j, LinearMap.trace k W ((b i).val * (u j).val) = if i = j then 1 else 0)
    (hs : s = ∑ i, TensorProduct.map (b i).val (u i).val) :
    (∀ a : A, exchanges A s a) ∧
    (∀ x : A, Module.finrank k (LinearMap.range x.val) = 1 → normalized A s x) := by
  subst s
  have ex := Q473.Actual17670.actual_exchange A b u hd
  refine ⟨ex, ?_⟩
  intro x hx
  have nd : ∀ a : A, (∀ z : A, LinearMap.trace k W (a.val * z.val) = 0) → a = 0 := by
    intro a ha
    have recov := reconstruct A b u hd a
    have hzero (i : I) : tr A (a * u i) = 0 := ha (u i)
    simpa only [hzero, zero_smul, Finset.sum_const_zero] using recov.symm
  obtain ⟨y,ht⟩ := trace_one_of_rank_one A nd x hx
  obtain ⟨_,hp,hne,hr⟩ := s06_17641_conditional x.val y.val hx ht
  let p := x * y
  have hid : p * p = p := Subtype.ext (show (x.val * y.val) * (x.val * y.val) =
      x.val * y.val from by rw [← pow_two]; exact hp)
  have nz : p ≠ 0 := fun h => hne (congrArg (fun z : A => z.val) h)
  have hc := contraction A b u hd p hid ht
  exact ⟨y,p,rfl,ht,hid,nz,hr,ex p,hc.1.trans hc.2⟩

theorem excludeNormalized (g : ℕ) (hz : aeval s (F k g) = 0) (hn : (F k g).eval 1 ≠ 0)
    (x : A) (pre : normalized A s x) : False := by
  obtain ⟨y,p,hxy,ht,hp,hne,hr,⟨hl,hu⟩,hc⟩ := pre
  have sums := PolyCoeff17671.support_sums (K := k) s g hz hn
  exact contractedExclusion (tr A) (LinearMap.trace k (W ⊗[k] W))
    (fun a b => TensorProduct.map a.val b.val) (Q473.Actual17670.tm A)
    (fun a b => tt a.val b.val) p hp ht (s06_17671_tensor_corner p.val hr)
    s hc hl hu (F k g).support (F k g).coeff sums.1 sums.2
end

variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype I] [DecidableEq I]
  (L : Type*) [Field L] [Algebra K L]
  (E : Subalgebra K (Module.End K V)) (e : Module.Basis I K E) (d : I → E)
  (dual : ∀ i j, LinearMap.trace K V ((e i).val * (d j).val) =
    if i = j then 1 else 0)

abbrev actual := Algebra.adjoin L (Set.range fun a : E => a.val.baseChange L)

private theorem moveBasis {k M J : Type*} [Field k] [AddCommGroup M] [Module k M]
    {P Q : Submodule k M} (eq : P = Q) (b : Module.Basis J k P) :
    ∃ b' : Module.Basis J k Q, ∀ i, (b' i).val = (b i).val := by
  subst Q
  exact ⟨b, fun _ => rfl⟩

include dual in
theorem base_pair :
    ∃ (b : Module.Basis I L (actual L E)) (u : I → actual L E),
      (∀ i, (b i).val = (e i).val.baseChange L) ∧
      (∀ i, (u i).val = (d i).val.baseChange L) ∧
      ∀ i j, LinearMap.trace L (L ⊗[K] V) ((b i).val * (u j).val) =
        if i = j then 1 else 0 := by
  have eq := Q473.TraceExtend17641.actual_adjoin L E e
  obtain ⟨b,hb'⟩ := moveBasis
    (k := L) (M := Module.End L (L ⊗[K] V)) (J := I)
    (P := Submodule.span L (Set.range fun i : I => (e i).val.baseChange L))
    (Q := (actual L E).toSubmodule)
    eq.symm (Q473.ActualDual17641.extendedBasis L e d dual)
  let u : I → actual L E := fun i => ⟨(d i).val.baseChange L,
    Algebra.subset_adjoin ⟨d i,rfl⟩⟩
  have hb (i : I) : (b i).val = (e i).val.baseChange L := by
    exact (hb' i).trans (Q473.ActualDual17641.extendedBasis_val L e d dual i)
  refine ⟨b,u,hb,fun i => rfl,?_⟩
  intro i j
  rw [hb]
  exact Q473.ActualDual17641.pairing L e d dual i j

include dual in
theorem actual_forward :
    let s := SL L (fun i => (e i).val) (fun i => (d i).val)
    (∀ a : actual L E, exchanges (actual L E) s a) ∧
    (∀ x : actual L E, Module.finrank L (LinearMap.range x.val) = 1 →
      normalized (actual L E) s x) := by
  intro s
  obtain ⟨b,u,hb,hu,hd⟩ := base_pair L E e d dual
  apply forward (actual L E) s b u hd
  simp only [s, SL, hb, hu]

include dual in
theorem actual_exclusion (g : ℕ)
    (hz : aeval (S (fun i => (e i).val) (fun i => (d i).val)) (F K g) = 0)
    (hn : (F K g).eval 1 ≠ 0) :
    ∀ x : actual L E, Module.finrank L (LinearMap.range x.val) ≠ 1 := by
  intro x hx
  have pre := (actual_forward L E e d dual).2 x hx
  exact excludeNormalized (actual L E) _ g
    (annihilator L (fun i => (e i).val) (fun i => (d i).val) g hz)
    (Swap17671EvalOne.eval_one_ne_zero K L g hn) x pre


include dual in
theorem actual_outer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K V) (g : ℕ)
    (hz : aeval (S (fun i => (e i).val) (fun i => (d i).val)) (F K g) = 0)
    (hn : (F K g).eval 1 ≠ 0) (u v : ι → L)
    (h : Matrix.vecMulVec u v ∈ (actual L E).map
      (LinearMap.toMatrixAlgEquiv (b.baseChange L)).toAlgHom) :
    Matrix.vecMulVec u v = 0 := by
  obtain ⟨a, ha, he⟩ := h
  let B := b.baseChange L
  change LinearMap.toMatrixAlgEquiv B a = Matrix.vecMulVec u v at he
  have bound : (Matrix.vecMulVec u v).rank ≤ 1 := by
    rw [Matrix.vecMulVec_eq (Fin 1)]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 1))
  have eq : (Matrix.vecMulVec u v).rank = Module.finrank L (LinearMap.range a) := by
    rw [← he, Matrix.rank_eq_finrank_range_toLin _ B B]
    change Module.finrank L (LinearMap.range
      (Matrix.toLinAlgEquiv B (LinearMap.toMatrixAlgEquiv B a))) = _
    rw [Matrix.toLinAlgEquiv_toMatrixAlgEquiv]
  rw [eq] at bound
  have ne : Module.finrank L (LinearMap.range a) ≠ 1 :=
    ActualExclusion17671.actual_exclusion L E e d dual g hz hn ⟨a, ha⟩
  have zero : Module.finrank L (LinearMap.range a) = 0 := by omega
  have az : a = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp zero)
  rw [← he, az, map_zero]

#print axioms actual_outer
end
end ActualExclusion17671
