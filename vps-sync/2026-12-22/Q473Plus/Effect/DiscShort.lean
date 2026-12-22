import Q473Plus.Effect.CubeVolume
import Q473Plus.Effect.ShortBasisCatalog
namespace Q473Plus.Effect.RankTables
open Matrix Module CornerTransport
variable {k : ℕ} {R V : Type} [Ring R] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]

theorem disc_short_vectors (cube : CubeMinimaReference) (b : Basis (Fin k) ℤ R)
    (p : R →+ R →+ ℤ) (f : R →+ V) (pos : ∀ x, p x x = 0 → x = 0)
    (innerp : ∀ x y, (p x y : ℝ) = inner ℝ (f x) (f y))
    (D : ℕ) (disc : (Matrix.of fun i j => p (b i) (b j)).det.natAbs ≤ D) :
    ∃ v : Fin k → R, (∀ x, ∃ n : ℤ, n ≠ 0 ∧ ∃ c : Fin k → ℤ, n • x = ∑ i, c i • v i) ∧
      (∀ c : Fin k → ℤ, (∑ i, c i • v i) = 0 → c = 0) ∧
      ∀ i, ‖f (v i)‖ ≤ (k : ℝ)^k * Real.sqrt D := by
  have pnorm (x : R) : (p x x : ℝ) = ‖f x‖ ^ 2 := by
    rw [innerp,real_inner_self_eq_norm_sq]
  have lower (x : R) (hx : f x ≠ 0) : 1 ≤ ‖f x‖ := by
    have hp : (0 : ℝ) < p x x := by rw [pnorm]; exact sq_pos_of_pos (norm_pos_iff.mpr hx)
    have ho : (1 : ℤ) ≤ p x x := Int.add_one_le_iff.mpr (by exact_mod_cast hp)
    have he : (1 : ℝ) ≤ p x x := by exact_mod_cast ho
    rw [pnorm] at he
    nlinarith [norm_nonneg (f x)]
  have hf : Function.Injective f := by
    intro a d h
    apply sub_eq_zero.mp
    apply pos
    have he := pnorm (a-d)
    rw [map_sub f,h,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at he
    exact_mod_cast he
  let E := b.equivFun.toAddEquiv
  let j := f.comp E.symm.toAddMonoidHom
  have inj : Function.Injective j := hf.comp E.symm.injective
  have finite (C : ℝ) : {x | ‖j x‖ ≤ C}.Finite := by
    have hinj := pairing_inj p b pos (fun x => ⟨1,one_ne_zero,_,by rw [one_smul]; exact (b.sum_repr x).symm⟩)
    let a := (pairingCoordinates p b).comp E.symm.toAddMonoidHom
    choose N hN using fun i : Fin k => exists_nat_gt (‖f (b i)‖ * C)
    let u : Fin k → ℤ := fun i => N i
    refine ((Set.finite_Icc (-u) u).preimage (hinj.comp E.symm.injective).injOn).subset ?_
    intro x hx
    have h (i : Fin k) : |a x i| ≤ u i := by
      have he : |(p (b i) (E.symm x) : ℝ)| ≤ (N i : ℝ) := by
        rw [innerp]
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans (hN i).le)
      exact_mod_cast he
    exact ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩
  have rank (u : Fin k → (Fin k → ℤ)) (i : Fin k) :
      ∃ x, j x ∉ Submodule.span ℝ (j '' (u '' Set.Iio i)) := by
    by_contra! bad
    have hle : Submodule.span ℝ (Set.range (fun t : Fin k => j (Pi.single t 1))) ≤
        Submodule.span ℝ (j '' (u '' Set.Iio i)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      exact bad _
    have h := (Submodule.finrank_mono hle).trans
      ((finrank_span_le_ncard _ ((Set.finite_Iio i).image u |>.image j)).trans
        ((Set.ncard_image_le (hs := (Set.finite_Iio i).image u)).trans
          (Set.ncard_image_le (hs := Set.finite_Iio i))))
    rw [finrank_span_eq_card (greedy_independent j inj finite), Fintype.card_fin,
      show Set.Iio i = (Finset.Iio i : Set (Fin k)) by ext; simp, Set.ncard_coe_finset,Fin.card_Iio] at h
    exact i.isLt.not_ge h
  obtain ⟨w,hw⟩ := greedy_vectors j finite rank
  obtain ⟨_,hm⟩ := greedy_volume (minkowski_cube cube k V) j inj finite w hw
  let v := fun i => E.symm (w i)
  have ind (c : Fin k → ℤ) (hc : (∑ i, c i • v i) = 0) : c = 0 := by
    apply greedy_kernel j w (fun i => (hw i).1) (AddEquiv.refl _) (Matrix.of fun i t => w t i)
      (fun _ => rfl)
    have hh := congrArg E hc
    simp only [map_sum,map_zsmul,map_zero,v,AddEquiv.apply_symm_apply] at hh
    funext i
    have hi := congrFun hh i
    simp only [Finset.sum_apply,Pi.smul_apply] at hi
    simpa only [Matrix.mulVec,dotProduct,Matrix.of_apply,zsmul_eq_mul,Int.cast_id,mul_comm] using hi
  have pinj := pairing_inj p b pos (fun x => ⟨1,one_ne_zero,_,by rw [one_smul]; exact (b.sum_repr x).symm⟩)
  let G := Matrix.of fun i t => pairingCoordinates p b (v t) i
  refine ⟨v,?_,ind,?_⟩
  · intro x
    refine ⟨G.det,?_, G.adjugate *ᵥ pairingCoordinates p b x, ?_⟩
    · intro h
      obtain ⟨c,hc,ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
      apply hc
      apply ind
      apply pinj
      rw [map_zero,map_sum]
      simp only [map_zsmul]
      refine Eq.trans ?_ ker
      funext i
      simp only [Finset.sum_apply,zsmul_eq_mul,Matrix.mulVec,dotProduct,G,Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · apply pinj
      rw [map_zsmul,gram_scale v (pairingCoordinates p b) G (fun _ _ => rfl)]
  · intro i
    have hb (i : Fin k) : j (Pi.single i 1) = f (b i) := by
      change f (E.symm _) = _
      congr 1
      exact E.symm_apply_eq.mpr (by funext t; simp [E,Pi.single_apply,eq_comm])
    have eq : Matrix.gram ℝ (fun i : Fin k => j (Pi.single i 1)) =
        (Int.castRingHom ℝ).mapMatrix (Matrix.of fun i t => p (b i) (b t)) := by
      ext a d
      rw [Matrix.gram_apply,hb,hb,← innerp]
      rfl
    rw [eq,← RingHom.map_det] at hm
    have hdisc : |(Int.castRingHom ℝ) (Matrix.of fun i t => p (b i) (b t)).det| ≤ (D : ℝ) := by
      simpa [Nat.cast_natAbs] using (Nat.cast_le (α := ℝ)).mpr disc
    have lo (t : Fin k) : 1 ≤ ‖j (w t)‖ := by
      apply lower (v t)
      intro h
      exact (hw t).1 (show j (w t) ∈ _ from (show j (w t) = 0 from h).symm ▸ Submodule.zero_mem _)
    apply le_trans _ (hm.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdisc) (by positivity)))
    rw [← Finset.mul_prod_erase _ (fun t => ‖j (w t)‖) (Finset.mem_univ i)]
    apply le_mul_of_one_le_right (norm_nonneg _)
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀
      (s := Finset.univ.erase i) (f := fun _ => (1 : ℝ)) (g := fun t => ‖j (w t)‖)
      (fun _ _ => zero_le_one) (fun t _ => lo t)

theorem disc_short_catalog (cube : CubeMinimaReference) (b : Basis (Fin k) ℤ R)
    (p : R →+ R →+ ℤ) (f : R →+ V) (pos : ∀ x, p x x = 0 → x = 0)
    (innerp : ∀ x y, (p x y : ℝ) = inner ℝ (f x) (f y))
    (submul : ∀ x y, ‖f (x*y)‖ ≤ ‖f x‖ * ‖f y‖)
    (D : ℕ) (disc : (Matrix.of fun i j => p (b i) (b j)).det.natAbs ≤ D) :
    ∃ C : CornerTransport.Coordinates (1 : R) k,
      CornerTransport.regularCoefficients C ∈ computedCatalog ((k^k * D)^2) ((k^k * D)^3) k := by
  obtain ⟨v,full,ind,short⟩ := disc_short_vectors cube b p f pos innerp D disc
  refine short_catalog p v pos full ind (fun x => ‖f x‖) (fun x => norm_nonneg _) ?_ submul (k^k * D) ?_
  · intro x y
    rw [innerp]
    exact abs_real_inner_le_norm _ _
  · intro i
    push_cast
    apply (short i).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    cases D with
    | zero => simp
    | succ n => exact (Real.sqrt_le_left (by positivity)).mpr (le_self_pow₀ (by norm_cast; omega) (by decide))
end Q473Plus.Effect.RankTables
