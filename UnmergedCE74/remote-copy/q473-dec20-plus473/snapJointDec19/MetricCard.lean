import MetricTorsion

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Variety Q473.ModelBridge Q473.PrimeBridge

theorem metric_division_bound {V U : Type} [AddCommGroup V] [AddCommGroup U] [Module ℝ U]
    (Λ : AddSubgroup V) (i : V →+ U) {n : ℕ} (basis : Λ ≃ₗ[ℤ] (Fin n → ℤ))
    (N : ℕ) (hn : 0 < N) :
    Finite ↥(division (U ⧸ Λ.map i) N) ∧
      Nat.card ↥(division (U ⧸ Λ.map i) N) ≤ N ^ n := by
  classical
  letI : NeZero N := ⟨hn.ne'⟩
  let q := QuotientAddGroup.mk' (Λ.map i)
  have reps : ∀ x : ↥(division (U ⧸ Λ.map i) N), ∃ v : U, ∃ z : Λ,
      q v = x.val ∧ i z.val = N • v := by
    intro x
    obtain ⟨v,hv⟩ := QuotientAddGroup.mk'_surjective (Λ.map i) x.val
    have hm : N • v ∈ Λ.map i := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change QuotientAddGroup.mk' (Λ.map i) (N • v) = 0
      rw [map_nsmul,hv]
      exact x.property
    obtain ⟨z,hz,he⟩ := hm
    exact ⟨v,⟨z,hz⟩,hv,he⟩
  choose v z hv hz using reps
  let f : ↥(division (U ⧸ Λ.map i) N) → Fin n → ZMod N :=
    fun x j => (basis (z x) j : ZMod N)
  have hf : Function.Injective f := by
    intro x y h
    have hd : ∀ j, ∃ a : ℤ, basis (z x - z y) j = (N : ℤ) * a := by
      intro j
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp
      rw [map_sub,Pi.sub_apply,Int.cast_sub,sub_eq_zero]
      exact congrFun h j
    choose c hc using hd
    let w := basis.symm c
    have hw : z x - z y = N • w := by
      apply basis.injective
      rw [map_nsmul,show basis w = c from basis.apply_symm_apply c]
      funext j
      rw [Pi.smul_apply,nsmul_eq_mul]
      exact hc j
    have he : v x - v y = i w.val := by
      apply sub_eq_zero.mp
      apply torsion_free_real N hn
      rw [smul_sub,smul_sub,← hz x,← hz y,← map_sub,← map_nsmul]
      exact sub_eq_zero.mpr (congrArg i (congrArg Subtype.val hw))
    apply Subtype.ext
    rw [← hv x,← hv y,← sub_eq_zero,← map_sub,he]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨w.val,w.property,rfl⟩
  letI : Finite ↥(division (U ⧸ Λ.map i) N) := Finite.of_injective f hf
  refine ⟨inferInstance,(Nat.card_le_card_of_injective f hf).trans ?_⟩
  simp [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card]

theorem algebraic_of_metric_basis {K : Type} [Field K] [NumberField K]
    (A : AbelianVariety K) (analytic : GeometricUniformisation)
    {V U : Type} [AddCommGroup V] [AddCommGroup U] [Module ℝ U]
    (Λ : AddSubgroup V) (i : V →+ U) (basis : Λ ≃ₗ[ℤ] (Fin (2*A.dim) → ℤ))
    (N : ℕ) (hn : 0 < N)
    (image : A.Points →+ (U ⧸ Λ.map i)) (imageInj : Function.Injective image) :
    ∀ y : U ⧸ Λ.map i, N • y = 0 → ∃ x, image x = y := by
  obtain ⟨ι,u,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 A
  obtain ⟨fx,hx⟩ := A.division_card_eq ι u N hn
  obtain ⟨fd,hd⟩ := metric_division_bound Λ i basis N hn
  apply algebraic_of_division_card N image imageInj fx fd
  apply Nat.le_antisymm _ (hd.trans hx.ge)
  let f : ↥(division A.Points N) → ↥(division (U ⧸ Λ.map i) N) :=
    fun x => ⟨image x.val,by
      change N • image x.val = 0
      rw [← map_nsmul,show N • x.val = 0 from x.property,map_zero]⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h =>
    Subtype.ext (imageInj (congrArg Subtype.val h)))

end Q473Plus.Effect.RankTables
