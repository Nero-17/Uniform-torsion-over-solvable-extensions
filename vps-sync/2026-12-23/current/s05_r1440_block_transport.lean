import s05_r1440_shear_index
import s05_r1440_scaled_intersection

noncomputable section
namespace Q473.CE74.BlockTransport1440
open ShearIndex1440 ShearColumns1440 ScaledIntersection KernelPairB

variable {D V : Type*} [Ring D] [AddCommGroup V] [Module ℚ V]
  (ι : D →ₗ[ℤ] V) (hi : Function.Injective ι) (S : Submodule ℚ V)

abbrev orderL := (S.restrictScalars ℤ).comap ι

def pairEquiv : (D × D) ≃ₗ[ℤ] (ι.range × ι.range) :=
  (LinearEquiv.ofInjective ι hi).prodCongr (LinearEquiv.ofInjective ι hi)

def ZE (z w : D) : (ι.range × ι.range) →ₗ[ℤ] (ι.range × ι.range) :=
  (pairEquiv ι hi).toLinearMap.comp
    ((Z z w).comp (pairEquiv ι hi).symm.toLinearMap)

theorem on_rep (z w : D) (x : D × D) :
    ZE ι hi z w (pairEquiv ι hi x) = pairEquiv ι hi (Z z w x) := by
  change pairEquiv ι hi (Z z w ((pairEquiv ι hi).symm (pairEquiv ι hi x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem representative (z w x y : D) :
    incl ι.range (ZE ι hi z w (pairEquiv ι hi (x,y))) = (ι (z*y), ι (-w*x)) := by
  rw [on_rep]
  rfl

theorem mem_pair (x : D × D) :
    pairEquiv ι hi x ∈ O2 ι.range S ↔ x ∈ Block (orderL ι S) := Iff.rfl

def blockEquiv : Block (orderL ι S) ≃+ O2 ι.range S where
  toFun x := ⟨pairEquiv ι hi x.val, (mem_pair ι hi S _).mpr x.property⟩
  invFun y := ⟨(pairEquiv ι hi).symm y.val, by
    apply (mem_pair ι hi S _).mp
    rw [LinearEquiv.apply_symm_apply]
    exact y.property⟩
  left_inv x := Subtype.ext ((pairEquiv ι hi).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((pairEquiv ι hi).apply_symm_apply y.val)
  map_add' x y := Subtype.ext (map_add (pairEquiv ι hi) x.val y.val)

theorem scale_iff (p : ℕ) (x : D × D) :
    pairEquiv ι hi x ∈ (scale (E := ι.range × ι.range) p).range ↔
      x ∈ (scale (E := D × D) p).range := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨(pairEquiv ι hi).symm y, (pairEquiv ι hi).injective ?_⟩
    change pairEquiv ι hi ((p^2) • (pairEquiv ι hi).symm y) = _
    rw [map_nsmul, LinearEquiv.apply_symm_apply]
    exact hy
  · rintro ⟨y,rfl⟩
    refine ⟨pairEquiv ι hi y, ?_⟩
    change (p^2) • pairEquiv ι hi y = pairEquiv ι hi ((p^2) • y)
    rw [map_nsmul]

def both := (blockEquiv ι hi S).prodCongr (blockEquiv ι hi S)

theorem kernel_transport (z w : D) (p : ℕ) :
    (reduction (O2 ι.range S) (ZE ι hi z w).toAddMonoidHom p).ker.comap
      (both ι hi S).toAddMonoidHom =
    (reduction (Block (orderL ι S)) (Z z w).toAddMonoidHom p).ker := by
  ext a
  rw [AddSubgroup.mem_comap, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  change (QuotientAddGroup.mk (pairEquiv ι hi a.2.val -
      ZE ι hi z w (pairEquiv ι hi a.1.val)) =
      (0 : (ι.range × ι.range) ⧸ (scale (E := ι.range × ι.range) p).range)) ↔
    QuotientAddGroup.mk (a.2.val - Z z w a.1.val) =
      (0 : (D × D) ⧸ (scale (E := D × D) p).range)
  rw [QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff, on_rep, ← map_sub]
  exact scale_iff ι hi p _

theorem transport_index (z w : D) (p : ℕ) :
    (reduction (O2 ι.range S) (ZE ι hi z w).toAddMonoidHom p).ker.index =
    (reduction (Block (orderL ι S)) (Z z w).toAddMonoidHom p).ker.index := by
  rw [← kernel_transport ι hi S z w p]
  exact (AddSubgroup.index_comap_of_surjective _
    (show Function.Surjective (both ι hi S).toAddMonoidHom from
      (both ι hi S).surjective)).symm

theorem block_transport {i m n : ℕ} (a : Module.Basis (Fin m) ℤ D)
    (b : Module.Basis (Fin i) ℤ (orderL ι S)) (one : (1 : D) ∈ orderL ι S)
    (sat : ∀ (t : ℤ), t ≠ 0 → ∀ x : D, t • x ∈ orderL ι S → x ∈ orderL ι S)
    (B : Module.Basis (Fin n) ℤ (D ⧸ orderL ι S)) (k : Fin n)
    (z : D) (hz : (orderL ι S).mkQ z = B k) (w : D) (p : ℕ) [Fact p.Prime] :
    let H := (reduction (O2 ι.range S) (ZE ι hi z w).toAddMonoidHom p).ker
    H.index ≠ 0 ∧ p^(4*i+2) ≤ H.index ∧ ∃ t : ℕ, H.index = p^t := by
  dsimp only
  rw [transport_index ι hi S z w p]
  obtain ⟨_, _, _, _, lower, power⟩ :=
    shear_index (orderL ι S) a b one sat B k z hz w p
  have hp : p.Prime := Fact.out
  exact ⟨(lt_of_lt_of_le (pow_pos hp.pos _) lower).ne', lower, power⟩

#print axioms representative
#print axioms kernel_transport
#print axioms block_transport
end Q473.CE74.BlockTransport1440
