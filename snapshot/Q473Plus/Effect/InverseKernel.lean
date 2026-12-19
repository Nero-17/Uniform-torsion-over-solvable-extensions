import Q473Plus.Effect.ClearInverse
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K S : Type} [Field K] [Field S] [Algebra K S] {n : ℕ}

theorem inverse_kernel (x : Fin n → S) (y : Fin (n+1) → S)
    (tail : ∀ i, y i.succ = x i) (f : MvPolynomial (Fin n) K)
    (unit : aeval x f * y 0 = 1) (E : Set (MvPolynomial (Fin n) K))
    (rel : RingHom.ker (aeval (R := K) x).toRingHom = Ideal.span E) :
    RingHom.ker (aeval (R := K) y).toRingHom =
      Ideal.span (insert (rename Fin.succ f * X 0 - 1) (rename Fin.succ '' E)) := by
  let I := Ideal.span (insert (rename Fin.succ f * X 0 - 1) (rename Fin.succ '' E))
  let v := (aeval (R := K) y).toRingHom
  have ev (p : MvPolynomial (Fin n) K) : v (rename Fin.succ p) = aeval x p := by
    have h : (aeval (R := K) y).comp (rename Fin.succ) = aeval x := by ext; simp [tail]
    exact DFunLike.congr_fun h p
  have sub : I ≤ RingHom.ker v := by
    apply Ideal.span_le.mpr
    rintro _ (rfl|⟨p,hp,rfl⟩)
    · apply RingHom.mem_ker.mpr
      rw [map_sub,map_one,map_mul,ev,show v (X 0) = y 0 from aeval_X _ _,unit,sub_self]
    · apply RingHom.mem_ker.mpr
      rw [ev]
      exact RingHom.mem_ker.mp (show p ∈ RingHom.ker (aeval (R := K) x).toRingHom by
        rw [rel];exact Ideal.subset_span hp)
  refine le_antisymm ?_ sub
  intro p hp
  have hu : rename Fin.succ f * X 0 - 1 ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  obtain ⟨m,q,hq⟩ := clear_inverse f I hu p
  let w := Ideal.Quotient.mk I
  have hzero : aeval x q = 0 := by
    have h := congrArg (Ideal.Quotient.lift I v (fun _ h => RingHom.mem_ker.mp (sub h))) hq
    rw [map_mul,map_pow,Ideal.Quotient.lift_mk,Ideal.Quotient.lift_mk,
      Ideal.Quotient.lift_mk,ev,ev,show v p = 0 from RingHom.mem_ker.mp hp,mul_zero] at h
    exact h.symm
  have hin : Ideal.span E ≤ I.comap (rename Fin.succ).toRingHom := by
    apply Ideal.span_le.mpr
    intro r hr
    exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨r,hr,rfl⟩)
  have hmem : rename Fin.succ q ∈ I :=
    hin (by rw [← rel];exact RingHom.mem_ker.mpr hzero : q ∈ Ideal.span E)
  have u : w (rename Fin.succ f) * w (X 0) = 1 := by
    have h : w (rename Fin.succ f * X 0 - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hu
    rwa [map_sub,map_one,map_mul,sub_eq_zero] at h
  have hz : w (rename Fin.succ f)^m * w p = 0 :=
    hq.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change w p = 0
  calc
    _ = (w (rename Fin.succ f) * w (X 0)) ^ m * w p := by rw [u,one_pow,one_mul]
    _ = 0 := by rw [mul_pow,mul_comm (_ ^ m),mul_assoc,hz,mul_zero]
end Q473Plus.Effect.Payload
