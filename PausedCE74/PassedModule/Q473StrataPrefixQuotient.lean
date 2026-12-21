import AtlasStrat23Avoid

namespace Q473Plus.Effect.FiniteProof.Strat23Support
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem prefixRingEquiv24 {R : Type} [CommRing R] (I J : Ideal R) (r : R)
    (h : I ≤ J) (hr : r ∈ J) (hJ : J ≤ I ⊔ Ideal.span {r}) :
    ∃ e : ((R ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I r}) ≃+* (R ⧸ J),
      ∀ x : R, e (Ideal.Quotient.mk _ (Ideal.Quotient.mk I x)) = Ideal.Quotient.mk J x := by
  let L := Ideal.span ({Ideal.Quotient.mk I r} : Set (R ⧸ I))
  have kill : L ≤ RingHom.ker (Ideal.Quotient.factor h) := by
    apply Ideal.span_le.mpr
    intro x hx
    have hxEq := Set.mem_singleton_iff.mp hx
    subst x
    exact (Ideal.Quotient.eq_zero_iff_mem.mpr hr : Ideal.Quotient.mk J r = 0)
  let f := Ideal.Quotient.lift L (Ideal.Quotient.factor h) (fun _ hx => kill hx)
  let q := (Ideal.Quotient.mk L).comp (Ideal.Quotient.mk I)
  have kill' : J ≤ RingHom.ker q := by
    apply hJ.trans
    apply sup_le
    · intro x hx
      change Ideal.Quotient.mk L (Ideal.Quotient.mk I x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    · apply Ideal.span_le.mpr
      intro x hx
      have hxEq := Set.mem_singleton_iff.mp hx
      subst x
      change Ideal.Quotient.mk L (Ideal.Quotient.mk I r) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  let g := Ideal.Quotient.lift J q (fun _ hx => kill' hx)
  have left : Function.LeftInverse g f := by
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    rfl
  have right : Function.RightInverse g f := by
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  exact ⟨RingEquiv.ofBijective f ⟨left.injective,right.surjective⟩,fun _ => rfl⟩

theorem chartPrefixRingEquiv24 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)
    (s : MvPolynomial B K) :
    let r := rename (fun b : B => some (Sum.inl b : B ⊕ T)) s
    let I := chartIdeal E g
    let J := chartIdeal (rename Sum.inl s :: E) g
    ∃ e : ((MvPolynomial (Option (B ⊕ T)) K ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I r}) ≃+*
        (MvPolynomial (Option (B ⊕ T)) K ⧸ J),
      ∀ x, e (Ideal.Quotient.mk _ (Ideal.Quotient.mk I x)) = Ideal.Quotient.mk J x := by
  intro r I J
  apply prefixRingEquiv24 I J r
  · apply Ideal.span_mono
    apply Set.insert_subset_insert
    exact Set.image_mono (fun x hx => List.mem_cons.mpr (Or.inr hx))
  · apply Ideal.subset_span
    apply Set.mem_insert_of_mem
    refine ⟨rename Sum.inl s, by simp, ?_⟩
    rw [rename_rename]
    rfl
  · apply Ideal.span_le.mpr
    intro q hq
    rcases hq with hq | ⟨a,ha,rfl⟩
    · exact (show I ≤ I ⊔ Ideal.span {r} from le_sup_left)
        (Ideal.subset_span (Or.inl hq))
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [rename_rename]
      exact (show Ideal.span {r} ≤ I ⊔ Ideal.span {r} from le_sup_right)
        (Ideal.subset_span (Set.mem_singleton r))
    · exact (show I ≤ I ⊔ Ideal.span {r} from le_sup_left)
        (Ideal.subset_span (Or.inr ⟨a,ha,rfl⟩))

end Q473Plus.Effect.FiniteProof.Strat23Support


