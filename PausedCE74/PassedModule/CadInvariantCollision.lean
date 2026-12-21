import CadAvoid
import CadQuotEval25

namespace Q473Plus.Cad

open Polynomial

set_option maxHeartbeats 800000 in
theorem invariant_collision2970
    {K L R G : Type} [Field K] [Infinite K] [Field L] [Algebra K L]
    [CommRing R] [Algebra K R] [Group G] [_root_.Finite G]
    (I : Ideal R) (act : G → (R ⧸ I) ≃ₐ[K] (R ⧸ I))
    (one : ∀ r, act 1 r = r)
    (mul : ∀ g h r, act g (act h r) = act (g * h) r)
    (x y : (R ⧸ I) →ₐ[K] L)
    (same : ∀ a : quotientInvariants25 I act, x a.val = y a.val) :
    ∃ g : G, ∀ r, x r = y (act g r) := by
  classical
  letI := Fintype.ofFinite G
  by_contra hn
  let diff (g : G) := x.toLinearMap - (y.comp (act g).toAlgHom).toLinearMap
  have proper : ∀ g ∈ (Finset.univ : Finset G), ∃ r, r ∉ (diff g).ker := by
    intro g _
    by_contra bad
    apply hn
    refine ⟨g, fun r => sub_eq_zero.mp ?_⟩
    change r ∈ (diff g).ker
    by_contra h
    exact bad ⟨r, h⟩
  obtain ⟨r, hr⟩ := avoid_finite_subspaces2970 Finset.univ (fun g => (diff g).ker) proper
  let p : Polynomial (R ⧸ I) := ∏ g : G, (X - C (act g r))
  have fixed (g : G) : p.map (act g).toRingHom = p := by
    change Polynomial.mapRingHom (act g).toRingHom p = p
    unfold p
    rw [map_prod]
    refine Eq.trans (Finset.prod_congr rfl ?_)
      (Equiv.prod_comp (Equiv.mulLeft g) (fun h => (X - C (act h r) : Polynomial (R ⧸ I))))
    intro h _
    change Polynomial.map (act g).toRingHom (X - C (act h r)) = X - C (act (g * h) r)
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    exact congrArg (fun b : R ⧸ I => (X - C b : Polynomial (R ⧸ I))) (mul g h r)
  have eq : p.map x.toRingHom = p.map y.toRingHom := by
    apply Polynomial.ext
    intro n
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    refine same ⟨p.coeff n, ?_⟩
    intro g
    have h := congrArg (fun q : Polynomial (R ⧸ I) => q.coeff n) (fixed g)
    change (p.map (act g).toRingHom).coeff n = p.coeff n at h
    rw [Polynomial.coeff_map] at h
    exact h
  have value (f : (R ⧸ I) →ₐ[K] L) :
      (p.map f.toRingHom).eval (x r) = ∏ g : G, (x r - f (act g r)) := by
    change (Polynomial.evalRingHom (x r)) (Polynomial.mapRingHom f.toRingHom p) = _
    unfold p
    rw [map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro g _
    change (Polynomial.map f.toRingHom (X - C (act g r))).eval (x r) = _
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    rfl
  have zero : (p.map x.toRingHom).eval (x r) = 0 := by
    rw [value]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by rw [one, sub_self])
  rw [eq, value] at zero
  exact (Finset.prod_ne_zero_iff.mpr (fun g hg => fun h => hr g hg h)) zero

set_option maxHeartbeats 900000 in
theorem invariant_collision_coordinates_L2970
    {K L G : Type} [Field K] [Infinite K] [Field L] [Algebra K L]
    [Group G] [_root_.Finite G]
    (I : Ideal (MvPolynomial (G ⊕ G) K))
    (act : G → (MvPolynomial (G ⊕ G) K ⧸ I) ≃ₐ[K] (MvPolynomial (G ⊕ G) K ⧸ I))
    (pull : ∀ g i, act g (Ideal.Quotient.mk I (MvPolynomial.X i)) =
      Ideal.Quotient.mk I (MvPolynomial.X (Sum.map (fun j => g * j) (fun j => g * j) i)))
    (u v u' v' : G → L)
    (hx : ∀ f ∈ I, MvPolynomial.aeval (Sum.elim u v) f = 0)
    (hy : ∀ f ∈ I, MvPolynomial.aeval (Sum.elim u' v') f = 0)
    (point : quotientInvariants25 I act →ₐ[K] L)
    (read : ∀ a, point a =
      quotientInvariantEval25 I act (MvPolynomial.aeval (Sum.elim u v)) hx a)
    (read' : ∀ a, point a =
      quotientInvariantEval25 I act (MvPolynomial.aeval (Sum.elim u' v')) hy a) :
    ∃ g : G, (∀ j, u j = u' (g * j)) ∧ ∀ j, v j = v' (g * j) := by
  let π := Ideal.Quotient.mkₐ K I
  have one : ∀ r, act 1 r = r := by
    have eq : (act 1).toAlgHom.comp π = π := by
      apply MvPolynomial.algHom_ext
      intro i
      change act 1 (Ideal.Quotient.mk I (MvPolynomial.X i)) =
        Ideal.Quotient.mk I (MvPolynomial.X i)
      rw [pull]
      cases i <;> simp
    intro r
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact DFunLike.congr_fun eq f
  have mul : ∀ g h r, act g (act h r) = act (g * h) r := by
    intro g h
    have eq : (act g).toAlgHom.comp ((act h).toAlgHom.comp π) =
        (act (g * h)).toAlgHom.comp π := by
      apply MvPolynomial.algHom_ext
      intro i
      change act g (act h (Ideal.Quotient.mk I (MvPolynomial.X i))) =
        act (g * h) (Ideal.Quotient.mk I (MvPolynomial.X i))
      rw [pull, pull, pull]
      cases i <;> simp [mul_assoc]
    intro r
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact DFunLike.congr_fun eq f
  obtain ⟨g, hg⟩ := invariant_collision2970 I act one mul
    (Ideal.Quotient.liftₐ I (MvPolynomial.aeval (Sum.elim u v)) hx)
    (Ideal.Quotient.liftₐ I (MvPolynomial.aeval (Sum.elim u' v')) hy)
    (fun a => (read a).symm.trans (read' a))
  have coord (i : G ⊕ G) :
      Sum.elim u v i = Sum.elim u' v' (Sum.map (fun j => g * j) (fun j => g * j) i) := by
    have h := hg (Ideal.Quotient.mk I (MvPolynomial.X i))
    rw [pull] at h
    change MvPolynomial.aeval (Sum.elim u v) (MvPolynomial.X i : MvPolynomial (G ⊕ G) K) =
      MvPolynomial.aeval (Sum.elim u' v')
        (MvPolynomial.X (Sum.map (fun j => g * j) (fun j => g * j) i) :
          MvPolynomial (G ⊕ G) K) at h
    simpa only [MvPolynomial.aeval_X] using h
  exact ⟨g, fun j => coord (Sum.inl j), fun j => coord (Sum.inr j)⟩

theorem invariant_collision_coordinates2970
    {K L G : Type} [Field K] [Infinite K] [Field L] [Algebra K L]
    [Group G] [_root_.Finite G]
    (I : Ideal (MvPolynomial (G ⊕ G) K))
    (act : G → (MvPolynomial (G ⊕ G) K ⧸ I) ≃ₐ[K] (MvPolynomial (G ⊕ G) K ⧸ I))
    (pull : ∀ g i, act g (Ideal.Quotient.mk I (MvPolynomial.X i)) =
      Ideal.Quotient.mk I (MvPolynomial.X (Sum.map (fun j => g * j) (fun j => g * j) i)))
    (u v u' v' : G → L)
    (hx : ∀ f ∈ I, MvPolynomial.aeval (Sum.elim u v) f = 0)
    (hy : ∀ f ∈ I, MvPolynomial.aeval (Sum.elim u' v') f = 0)
    (point : quotientInvariants25 I act →ₐ[K] K)
    (read : ∀ a, algebraMap K L (point a) =
      quotientInvariantEval25 I act (MvPolynomial.aeval (Sum.elim u v)) hx a)
    (read' : ∀ a, algebraMap K L (point a) =
      quotientInvariantEval25 I act (MvPolynomial.aeval (Sum.elim u' v')) hy a) :
    ∃ g : G, (∀ j, u j = u' (g * j)) ∧ ∀ j, v j = v' (g * j) := by
  exact invariant_collision_coordinates_L2970 I act pull u v u' v' hx hy
    ((Algebra.ofId K L).comp point) read read'

end Q473Plus.Cad
