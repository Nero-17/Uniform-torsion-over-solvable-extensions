import Q473Plus.Lie.TraceFrame
import Q473Plus.Lie.StableCoordinates
namespace Q473Plus.Lie.Nearby
open Matrix Primes Q473Plus.Effect.Swap
variable {V F J : Type} [CommRing V] [Field F] [Algebra V F]
  [Fintype J] [DecidableEq J] {s : J → ℕ} {d : ℕ}

abbrev Components (s : J → ℕ) (F : Type) := ∀ i, Matrix (Fin (s i)) (Fin (s i)) F
def elementary (s : J → ℕ) (F : Type) [Field F] (i : J) (u v : Fin (s i)) :
    Components s F := Pi.single i (Matrix.single u v (1 : F))

theorem elementary_diag :
    (∑ i, ∑ u, elementary s F i u u) = 1 := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · ext a b
    simp [Finset.sum_apply,elementary,Matrix.sum_apply,Matrix.single_apply,Matrix.one_apply,ite_and]
  · intro i _ h
    simp [Finset.sum_apply, elementary, Pi.single_eq_of_ne (Ne.symm h)]
  · simp

theorem elementary_expansion (A : Components s F) :
    A = ∑ i, ∑ u, ∑ v, A i u v • elementary s F i u v := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · ext a b
    simp [Finset.sum_apply,elementary,Matrix.sum_apply,Matrix.single_apply,
      ite_and]
  · intro i _ h
    simp [Finset.sum_apply, elementary, Pi.single_eq_of_ne (Ne.symm h)]
  · simp

def componentChange (P Q : Components s F) (pq : P * Q = 1) (qp : Q * P = 1) :
    Components s F ≃ₐ[F] Components s F where
  toFun A := P * A * Q
  invFun A := Q * A * P
  left_inv A := by simp only [← mul_assoc, qp,one_mul]; rw [mul_assoc,qp,mul_one]
  right_inv A := by simp only [← mul_assoc, pq,one_mul]; rw [mul_assoc,pq,mul_one]
  map_mul' A B := by simp only [mul_assoc]; rw [← mul_assoc Q P,qp,one_mul]
  map_add' A B := by rw [mul_add,add_mul]
  commutes' r := by rw [← Algebra.commutes, mul_assoc,pq,mul_one]

def pulledUnits {E : Subalgebra F (Matrix (Fin d) (Fin d) F)}
    (f : E ≃ₐ[F] Components s F) (i : J) (u v : Fin (s i)) :=
  E.val (f.symm (elementary s F i u v))

theorem pulled_integral {E : Subalgebra F (Matrix (Fin d) (Fin d) F)}
    (f : E ≃ₐ[F] Components s F) (A : E)
    (hA : ∀ i u v, IsLocalization.IsInteger V (f A i u v)) :
    A.val ∈ Submodule.span V (Set.range (unitsFamily (pulledUnits f))) := by
  let ρ := E.val.comp f.symm.toAlgHom
  have h : A.val = ρ (f A) := by simp [ρ]
  rw [h,elementary_expansion (f A)]
  simp only [map_sum, map_smul]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun u _ =>
    Submodule.sum_mem _ fun v _ => ?_
  obtain ⟨a,ha⟩ := hA i u v
  rw [← ha,algebraMap_smul]
  exact Submodule.smul_mem _ a (units_mem (pulledUnits f) i u v)

theorem pulled_relations {E : Subalgebra F (Matrix (Fin d) (Fin d) F)}
    (f : E ≃ₐ[F] Components s F) :
    let D := pulledUnits f
    (∀ i u v w, D i u v * D i v w = D i u w) ∧
    (∀ i j, i ≠ j → ∀ u v w k, D i u v * D j w k = 0) ∧
    (∀ i u v w k, v ≠ w → D i u v * D i w k = 0) ∧
    (∑ i, ∑ u, D i u u) = 1 ∧ (∀ i u, D i u u ≠ 0) ∧
    Submodule.span F (Set.range (unitsFamily D)) = E.toSubmodule := by
  dsimp only [pulledUnits]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro i u v w
    rw [← map_mul,← map_mul]
    congr 2
    funext j
    by_cases h : j = i
    · subst j
      simp [elementary,Matrix.single_mul_single_same]
    · simp [elementary,Pi.single_eq_of_ne h]
  · intro i j h u v w k
    rw [← map_mul,← map_mul]
    have hz : elementary s F i u v * elementary s F j w k = 0 := by
      funext b
      by_cases hb : b = i
      · subst b
        simp [elementary,Pi.single_eq_of_ne h]
      · simp [elementary,Pi.single_eq_of_ne hb]
    rw [hz,map_zero,map_zero]
  · intro i u v w k h
    rw [← map_mul,← map_mul]
    have hz : elementary s F i u v * elementary s F i w k = 0 := by
      funext b
      by_cases hb : b = i
      · subst b
        simp [elementary,Matrix.single_mul_single_of_ne _ _ _ _ h]
      · simp [elementary,Pi.single_eq_of_ne hb]
    rw [hz,map_zero,map_zero]
  · simp only [← map_sum, elementary_diag, map_one]
  · intro i u h
    have e : elementary s F i u u = 0 := by
      apply f.symm.injective
      rw [map_zero]
      exact Subtype.ext h
    have hh := congrArg (fun A : Components s F => A i u u) e
    simp [elementary] at hh
  · apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,u,v⟩,rfl⟩
      exact (f.symm (elementary s F i u v)).property
    · intro A hA
      exact pulled_integral (V := F) f ⟨A,hA⟩ (fun i u v => ⟨_,rfl⟩)

theorem closed_generators {I A : Type} [Ring A] [Algebra V A] (y : I → A)
    (h : ∀ i j, y i * y j ∈ Submodule.span V (Set.range y))
    (X : A) (hx : X ∈ Submodule.span V (Set.range y))
    (Y : A) (hy : Y ∈ Submodule.span V (Set.range y)) :
    X * Y ∈ Submodule.span V (Set.range y) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add X Y _ _ a b => rw [add_mul]; exact Submodule.add_mem _ a b
  | smul c X _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c a
  | mem X hm =>
    obtain ⟨i,rfl⟩ := hm
    induction hy using Submodule.span_induction with
    | zero => simp
    | add X Y _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
    | smul c X _ a => rw [mul_smul_comm]; exact Submodule.smul_mem _ c a
    | mem Y hm =>
      obtain ⟨j,rfl⟩ := hm
      exact h i j

variable [IsDomain V] [ValuationRing V] [IsFractionRing V F]
theorem integral_components {I : Type} [Fintype I]
    (E : Subalgebra F (Matrix (Fin d) (Fin d) F)) (f : E ≃ₐ[F] Components s F)
    (x : I → Matrix (Fin d) (Fin d) F) (he : ∀ t, x t ∈ E)
    (one : ∃ c : I → V, (1 : Matrix (Fin d) (Fin d) F) = ∑ t, c t • x t)
    (mul : ∀ i j, ∃ c : I → V, x i * x j = ∑ t, c t • x t) :
    ∃ f' : E ≃ₐ[F] Components s F, ∀ t, x t ∈ Submodule.span V
      (Set.range (unitsFamily (pulledUnits f'))) := by
  let X : I → E := fun t => ⟨x t,he t⟩
  let y := fun i t => f (X t) i
  have transport (A : E) (c : I → V) (ha : A.val = ∑ t, c t • x t) (i : J) :
      f A i ∈ Submodule.span V (Set.range (y i)) := by
    have hh : A = ∑ t, algebraMap V F (c t) • X t := by
      apply Subtype.ext
      change A.val = E.val _
      rw [ha,map_sum]
      simp only [algebraMap_smul]
      rfl
    rw [hh,map_sum,Finset.sum_apply]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [map_smul,Pi.smul_apply,algebraMap_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self t))
  have ho (i : J) : (1 : Matrix (Fin (s i)) (Fin (s i)) F) ∈
      Submodule.span V (Set.range (y i)) := by
    obtain ⟨c,h⟩ := one
    simpa only [map_one,Pi.one_apply] using transport 1 c h i
  have hm (i : J) (t u : I) : y i t * y i u ∈ Submodule.span V (Set.range (y i)) := by
    obtain ⟨c,h⟩ := mul t u
    simpa only [map_mul,Pi.mul_apply,y] using transport (X t * X u) c h i
  choose P Q qp pq hint using fun i => stable_coordinates (y i) (ho i)
    (closed_generators _ (hm i))
  let f' := f.trans (componentChange P Q (funext pq) (funext qp))
  refine ⟨f',fun t => pulled_integral (V := V) f' (X t) ?_⟩
  intro i u v
  obtain ⟨B,hB⟩ := hint i (y i t) (Submodule.subset_span (Set.mem_range_self t))
  exact ⟨B u v,congrArg (fun A => A u v) hB⟩

variable {p a : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra ℚ_[p] L]
theorem split_order_frame [CharZero F] {g : ℕ}
    (O : LocalIntegers p L) (S : Set (Mat d p)) (φ : O.V →+* V)
    (hp : (p : V) ≠ 0) (nonunit : ¬ IsUnit (p : V))
    (z : ∀ i, Fin (s i))
    (G : Matrix (Σ i, Fin (s i) × Fin (s i)) (Σ i, Fin (s i) × Fin (s i)) V)
    (hd : G.det ∣ (p : V)^a)
    (x : (Σ i, Fin (s i) × Fin (s i)) → Matrix (Fin d) (Fin d) F)
    (one : ∃ c : (Σ i, Fin (s i) × Fin (s i)) → V, (1 : Matrix (Fin d) (Fin d) F) = ∑ t, c t • x t)
    (mul : ∀ i j, ∃ c : (Σ i, Fin (s i) × Fin (s i)) → V, x i * x j = ∑ t, c t • x t)
    (hint : ∀ i k j, IsLocalization.IsInteger V (x i k j))
    (hg : ∀ i j, algebraMap V F (G i j) = Matrix.trace (x i * x j))
    (E : Subalgebra F (Matrix (Fin d) (Fin d) F)) (f : E ≃ₐ[F] Components s F)
    (he : ∀ t, x t ∈ E)
    (hspan : ∀ a ∈ E, ∃ c : (Σ i, Fin (s i) × Fin (s i)) → F, a = ∑ t, c t • x t)
    (R : Matrix (Fin d × Fin d) (Fin d × Fin d) F)
    (hR : ∀ i j a b, R (i,j) (a,b) = ∑ t, x t i a *
      (∑ k, (((algebraMap V F).mapMatrix G)⁻¹ t k) • x k) j b)
    (poly : swapPoly R (2*g) = 0)
    (mem : ∀ t : S, (t.val.map (φ.comp (algebraMap ℤ_[p] O.V))).map (algebraMap V F) ∈ E) :
    Nonempty (SplitFrame O S a) := by
  obtain ⟨f',hx⟩ := integral_components E f x he one mul
  obtain ⟨mult,off,cross,diag,nz,cover⟩ := pulled_relations f'
  exact trace_frame O S φ hp nonunit (pulledUnits f') z mult off cross diag nz G hd x hx
    hint hg E he hspan cover R hR poly mem

end Q473Plus.Lie.Nearby
