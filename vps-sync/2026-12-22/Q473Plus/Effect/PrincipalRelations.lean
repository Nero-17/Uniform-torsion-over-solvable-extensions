import Q473Plus.Effect.RefineEquations
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K R S : Type} [Field K] [CommRing R] [Algebra K R] [CommRing S]
    [Algebra K S] [Algebra R S] [IsScalarTower K R S] {n : ℕ}

theorem principal_relations (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (E : List (Formula K (Fin n))) (rel : relations x E)
    (f : Formula K (Fin n)) (r : R) (hr : chartExpression x f = r)
    [IsLocalization.Away r S]
    (y : Fin (n+1) → S) (tail : ∀ i, y i.succ = algebraMap R S (x i))
    (unit : algebraMap R S r * y 0 = 1) :
    Algebra.adjoin K (Set.range y) = ⊤ ∧ relations y (refineEquations E f) := by
  let g := IsScalarTower.toAlgHom K R S
  constructor
  · let B := Algebra.adjoin K (Set.range y)
    have h : Algebra.adjoin K (Set.range x) ≤ B.comap g := by
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact Algebra.subset_adjoin ⟨i.succ, tail i⟩
    rw [full] at h
    apply top_unique
    intro z _
    obtain ⟨m,a,ha⟩ := IsLocalization.Away.surj r z
    have h₁ : algebraMap R S a ∈ B := h (show a ∈ (⊤ : Subalgebra K R) from trivial)
    have h₂ : y 0 ∈ B := Algebra.subset_adjoin ⟨0,rfl⟩
    have hz : z = algebraMap R S a * y 0 ^ m := by
      rw [← ha, mul_assoc, ← mul_pow, unit, one_pow, mul_one]
    rw [hz]
    exact B.mul_mem h₁ (B.pow_mem h₂ m)
  rw [relations,refined_polys]
  let F := f.poly id
  let D := Formula.poly id '' {p | p ∈ E}
  let I := Ideal.span (insert (rename Fin.succ F * X 0 - 1) (rename Fin.succ '' D))
  let v := (aeval (R := K) y).toRingHom
  have ev (p : MvPolynomial (Fin n) K) :
      v (rename Fin.succ p) = algebraMap R S (aeval x p) := by
    have e : (aeval (R := K) y).comp (rename Fin.succ) = g.comp (aeval x) := by
      ext i
      simp [tail,g]
    exact DFunLike.congr_fun e p
  have hf : aeval x F = r := (expression_aeval x f).trans hr
  have sub : I ≤ RingHom.ker v := by
    apply Ideal.span_le.mpr
    rintro _ (rfl|⟨p,hp,rfl⟩)
    · apply RingHom.mem_ker.mpr
      rw [map_sub,map_one,map_mul,ev,hf,show v (X 0) = y 0 from aeval_X _ _,unit,sub_self]
    · apply RingHom.mem_ker.mpr
      have he : aeval x p = 0 := RingHom.mem_ker.mp
        (show p ∈ RingHom.ker (aeval (R := K) x).toRingHom by
          rw [show RingHom.ker (aeval (R := K) x).toRingHom = Ideal.span D from rel]
          exact Ideal.subset_span hp)
      rw [ev, he, map_zero]
  refine le_antisymm ?_ sub
  intro p hp
  have hu : rename Fin.succ F * X 0 - 1 ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  obtain ⟨m,q,hq⟩ := clear_inverse F I hu p
  let w := Ideal.Quotient.mk I
  have hzero : algebraMap R S (aeval x q) = 0 := by
    have h := congrArg (Ideal.Quotient.lift I v (fun _ h => RingHom.mem_ker.mp (sub h))) hq
    rw [map_mul,map_pow,Ideal.Quotient.lift_mk,Ideal.Quotient.lift_mk,
      Ideal.Quotient.lift_mk,ev,ev,show v p = 0 from RingHom.mem_ker.mp hp,mul_zero] at h
    exact h.symm
  obtain ⟨⟨_,k,rfl⟩,hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers r) S).mp
    (hzero.trans (map_zero (algebraMap R S)).symm)
  have hin : Ideal.span D ≤ I.comap (rename Fin.succ).toRingHom := by
    apply Ideal.span_le.mpr
    intro a ha
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨a,ha,rfl⟩)
  have hmem : rename Fin.succ (F^k * q) ∈ I := by
    apply hin
    rw [← show RingHom.ker (aeval (R := K) x).toRingHom = Ideal.span D from rel]
    apply RingHom.mem_ker.mpr
    change aeval x (F^k * q) = 0
    rw [map_mul,map_pow,hf]
    exact hk.trans (mul_zero _)
  have u : w (rename Fin.succ F) * w (X 0) = 1 := by
    have h : w (rename Fin.succ F * X 0 - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu
    rwa [map_sub,map_one,map_mul,sub_eq_zero] at h
  have hz : w (rename Fin.succ F)^(k+m) * w p = 0 := by
    have h : w (rename Fin.succ (F^k * q)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_mul,map_pow,map_mul,map_pow] at h
    rw [pow_add,mul_assoc,hq]
    exact h
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change w p = 0
  calc
    _ = (w (rename Fin.succ F) * w (X 0)) ^ (k+m) * w p := by rw [u,one_pow,one_mul]
    _ = 0 := by rw [mul_pow,mul_comm (_ ^ _),mul_assoc,hz,mul_zero]
theorem away_relations (x : Fin n → R) (full : Algebra.adjoin K (Set.range x) = ⊤)
    (E : List (Formula K (Fin n))) (rel : relations x E)
    (f : Formula K (Fin n)) (r : R) (hr : chartExpression x f = r) :
    let y := Fin.cons (α := fun _ => Localization.Away r)
      (IsLocalization.Away.invSelf r) (fun i => algebraMap R (Localization.Away r) (x i))
    Algebra.adjoin K (Set.range y) = ⊤ ∧ relations y (refineEquations E f) := by
  intro y
  exact principal_relations x full E rel f r hr y (fun i => by simp [y])
    (by simp [y])
end Q473Plus.Effect.Payload
