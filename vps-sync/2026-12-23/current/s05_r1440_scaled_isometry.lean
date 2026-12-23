import Mathlib

open Module MeasureTheory
namespace Q473.ScaledIsometry1440

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def scaled (n : ℕ) (A : Submodule ℤ V) : Submodule ℤ V :=
  (A.toAddSubgroup.map (nsmulAddMonoidHom (α := V) n)).toIntSubmodule

noncomputable def idx (L R : Submodule ℤ V) := L.toAddSubgroup.relIndex R.toAddSubgroup

lemma mem_scaled {x : V} {n : ℕ} {A : Submodule ℤ V} :
    x ∈ scaled n A ↔ ∃ y ∈ A, n • y = x := Iff.rfl

lemma below (n : ℕ) (L : Submodule ℤ V) : scaled n L ≤ L := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_scaled.mp hx
  exact L.toAddSubgroup.nsmul_mem hy n

variable (R : Submodule ℤ V) [DiscreteTopology R] [hr : IsZLattice ℝ R]

lemma full (L : Submodule ℤ V) [DiscreteTopology L] (hi : idx L R ≠ 0) :
    IsZLattice ℝ L := by
  constructor
  apply top_unique
  rw [← hr.span_top]
  apply Submodule.span_le.mpr
  intro x hx
  let H := L.toAddSubgroup.comap R.toAddSubgroup.subtype
  let y : R.toAddSubgroup := ⟨x, hx⟩
  have hc : Nat.card (R.toAddSubgroup ⧸ H) = idx L R := rfl
  have hm : idx L R • y ∈ H := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' H (idx L R • y) = 0
    rw [map_nsmul]
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mp
    rw [← hc]
    exact addOrderOf_dvd_natCard _
  have hz : (idx L R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
  have ht : (idx L R : ℝ) • x ∈ Submodule.span ℝ (L : Set V) := by
    rw [Nat.cast_smul_eq_nsmul]
    exact Submodule.subset_span (show idx L R • x ∈ L from hm)
  change x ∈ Submodule.span ℝ (L : Set V)
  have hxspan := (Submodule.span ℝ (L : Set V)).smul_mem (idx L R : ℝ)⁻¹ ht
  rw [inv_smul_smul₀ hz] at hxspan
  exact hxspan

lemma scale_idx {i : ℕ} (b : Basis (Fin (4*i)) ℤ R)
    {L : Submodule ℤ V} (hl : L ≤ R) (n : ℕ) (hn : n ≠ 0) :
    idx (scaled n L) R = n ^ (4*i) * idx L R := by
  letI : Module.Free ℤ R.toAddSubgroup.toIntSubmodule := Module.Free.of_basis b
  letI : Module.Finite ℤ R.toAddSubgroup.toIntSubmodule := Module.Finite.of_basis b
  have hrank : finrank ℤ R.toAddSubgroup = 4*i := by
    change finrank ℤ R = _
    rw [finrank_eq_card_basis b, Fintype.card_fin]
  have hmap : scaled n L ≤ scaled n R := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_scaled.mp hx
    exact mem_scaled.mpr ⟨y, hl hy, rfl⟩
  have inj : Function.Injective (nsmulAddMonoidHom (α := V) n) := by
    intro x y e
    change n • x = n • y at e
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at e
    simpa only [inv_smul_smul₀ hn'] using congrArg (fun z : V => (n : ℝ)⁻¹ • z) e
  have h₁ : idx (scaled n L) (scaled n R) = idx L R :=
    AddSubgroup.relIndex_map_map_of_injective L.toAddSubgroup R.toAddSubgroup inj
  have h₂ : idx (scaled n R) R = n ^ (4*i) := by
    rw [← hrank]
    exact AddSubgroup.relIndex_map_nsmul n R.toAddSubgroup
  calc
    _ = idx (scaled n L) (scaled n R) * idx (scaled n R) R :=
      (AddSubgroup.relIndex_mul_relIndex (scaled n L).toAddSubgroup
        (scaled n R).toAddSubgroup R.toAddSubgroup hmap (below n R)).symm
    _ = _ := by rw [h₁, h₂, Nat.mul_comm]

lemma equal_idx [FiniteDimensional ℝ V] (L K : Submodule ℤ V)
    (hl : L ≤ R) (hk : K ≤ R) (il : idx L R ≠ 0) (ik : idx K R ≠ 0)
    (G : V ≃ₗᵢ[ℝ] V) (hg : ∀ x, x ∈ L ↔ G x ∈ K) :
    idx L R = idx K R := by
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  letI : DiscreteTopology L := DiscreteTopology.of_subset
    (s := (R : Set V)) (t := (L : Set V)) inferInstance hl
  letI : DiscreteTopology K := DiscreteTopology.of_subset
    (s := (R : Set V)) (t := (K : Set V)) inferInstance hk
  letI := full R L il
  letI := full R K ik
  have he : L = ZLattice.comap ℝ K G.toContinuousLinearEquiv.toLinearMap := by
    ext x
    exact hg x
  have hc : ZLattice.covolume L = ZLattice.covolume K := by
    have t := ZLattice.covolume_comap K volume volume
      (e := G.toContinuousLinearEquiv) G.measurePreserving
    exact (congrArg (fun T : Submodule ℤ V => ZLattice.covolume T volume) he).trans t
  apply Nat.cast_injective (R := ℝ)
  unfold idx
  rw [← ZLattice.covolume_div_covolume_eq_relIndex' L R hl,
    ← ZLattice.covolume_div_covolume_eq_relIndex' K R hk, hc]

theorem scaled_isometry {i p q : ℕ} (b : Basis (Fin (4*i)) ℤ R)
    (A B : Submodule ℤ V) (G : V ≃ₗᵢ[ℝ] V) (hg : G '' (A : Set V) = (B : Set V))
    (hp : p.Prime) (hq : q.Prime) (ha : scaled p A ≤ R) (hb : scaled q B ≤ R)
    (ipa : idx (scaled p A) R ≠ 0) (iqb : idx (scaled q B) R ≠ 0) :
    q ^ (4*i) * idx (scaled p A) R = p ^ (4*i) * idx (scaled q B) R := by
  have hs : Submodule.span ℝ (Set.range (R.subtype ∘ b)) = ⊤ := by
    rw [← Submodule.span_span_of_tower ℤ, Set.range_comp, ← Submodule.map_span,
      Basis.span_eq, Submodule.map_top, Submodule.range_subtype, hr.span_top]
  letI : FiniteDimensional ℝ V := by
    apply Module.Finite.of_fg_top
    rw [← hs]
    exact Submodule.fg_span (Set.finite_range _)
  have l := scale_idx R b ha q hq.ne_zero
  have k := scale_idx R b hb p hp.ne_zero
  rw [← l, ← k]
  apply equal_idx R _ _ ((below q _).trans ha) ((below p _).trans hb)
    (by rw [l]; exact mul_ne_zero (pow_ne_zero _ hq.ne_zero) ipa)
    (by rw [k]; exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) iqb) G
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_scaled.mp hx
    obtain ⟨z, hz, rfl⟩ := mem_scaled.mp hy
    have hz' : G z ∈ B := by rw [← SetLike.mem_coe, ← hg]; exact ⟨z, hz, rfl⟩
    exact mem_scaled.mpr ⟨q • G z, mem_scaled.mpr ⟨G z, hz', rfl⟩,
      by rw [map_nsmul, map_nsmul, smul_comm]⟩
  · intro hx
    obtain ⟨y, hy, ey⟩ := mem_scaled.mp hx
    obtain ⟨z, hz, rfl⟩ := mem_scaled.mp hy
    rw [← SetLike.mem_coe, ← hg] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    refine mem_scaled.mpr ⟨p • w, mem_scaled.mpr ⟨w, hw, rfl⟩, G.injective ?_⟩
    rw [map_nsmul, map_nsmul, smul_comm, ey]

end Q473.ScaledIsometry1440
