import Q473.Division.WeilIsogeny
import Q473.Variety.Analytic

/-! Every element fixing the division tower fixes all prime-power roots.
The level in the proof can be raised above the polarisation denominator. -/

noncomputable section
namespace Q473.Division
open Q473.Variety Q473.Main Q473.DepthBridge

variable {K : Type} [Field K] {Y D : AbelianVariety K} {N : ℕ}

theorem FiniteWeilLevel.value_nsmul_right (e : FiniteWeilLevel Y D N)
    (x : Y.Points) (z : D.Points) (hx : N • x = 0) (hz : N • z = 0) (a : ℕ) :
    e.value x (a • z) = e.value x z ^ a := by
  have ha : N • (a • z) = 0 := by rw [smul_comm, hz, smul_zero]
  rw [e.value_torsion _ _ hx ha, e.value_torsion _ _ hx hz]
  change characterValue (e.duality (a • (⟨z, hz⟩ : ↥(division D.Points N)))) ⟨x, hx⟩ = _
  rw [map_nsmul]
  rfl

private theorem fixed_power_root {p n m : ℕ} [Fact p.Prime]
    (s : Field.absoluteGaloisGroup K) (u : (AlgebraicClosure K)ˣ)
    (hfix : (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from s) u = u)
    (hne : u ^ (p ^ n) ≠ 1) (hpow : u ^ (p ^ m) = 1)
    (z : AlgebraicClosure K) (hz : z ^ (p ^ (n+1)) = 1) :
    (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from s) z = z := by
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp
    (orderOf_dvd_of_pow_eq_one hpow)
  have hnk : n+1 ≤ k := by
    by_contra! h
    apply hne
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [hk]
    exact pow_dvd_pow _ (Nat.le_of_lt_succ h)
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  have hu : IsPrimitiveRoot (u : AlgebraicClosure K) (p ^ k) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hk)
  have hz' : z ^ (p ^ k) = 1 := by
    obtain ⟨d, hd⟩ := pow_dvd_pow p hnk
    rw [hd, pow_mul, hz, one_pow]
  obtain ⟨a, _, ha⟩ := hu.eq_pow_of_pow_eq_one hz'
  rw [← ha, map_pow, hfix]

variable [NumberField K] (A : AbelianVariety K) (p : ℕ) [Fact p.Prime]

/-- A single high enough finite level detects all roots of the prescribed order. -/
theorem divisionKernel_fixes_power_roots (hg : 0 < A.dim)
    (uniform : AnalyticUniformisation A) (weil : PolarisedWeilPairings)
    (s : Field.absoluteGaloisGroup K) (hs : s ∈ divisionKernel (torsionAction A p))
    (n : ℕ) (z : AlgebraicClosure K) (hz : z ^ (p ^ (n+1)) = 1) :
    (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from s) z = z := by
  obtain ⟨D, f, hsurj, hker, E⟩ := weil K A hg
  obtain ⟨r, hr⟩ := pointwise_quasi_inverse f.pts hsurj
  obtain ⟨ι, t, _⟩ := uniform
  have hp := (Fact.out : p.Prime)
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (p ^ n * Nat.card f.pts.ker) hp.one_lt
  let N := p ^ (m+1)
  have hN : 0 < N := pow_pos hp.pos _
  have hlt : p ^ n * Nat.card f.pts.ker < N :=
    hm.trans (pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self m))
  let c := A.divisionEquiv ι t N hN
  let x := c.symm (fun _ => 1)
  have hx : N • x.val = 0 := x.property
  have hfx : N • f.pts x.val = 0 := by rw [← map_nsmul, hx, map_zero]
  have hne : p ^ n • f.pts x.val ≠ 0 := by
    intro he
    have he' := congrArg r he
    rw [map_nsmul, hr, map_zero, ← mul_smul] at he'
    have hh : (p ^ n * Nat.card f.pts.ker) • x = 0 := Subtype.ext he'
    have h := congrArg c hh
    rw [map_nsmul, map_zero, show c x = fun _ => 1 from c.apply_symm_apply _] at h
    have h1 : (p ^ n * Nat.card f.pts.ker) • (1 : ZMod N) = 0 :=
      congrFun h ⟨0, Nat.mul_pos (by decide) hg⟩
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h1
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.mul_pos (pow_pos hp.pos _) Nat.card_pos) h1)
  obtain ⟨e⟩ := E N hN
  obtain ⟨y, hy, hval⟩ := e.value_separate _ (by rw [smul_comm, hfx, smul_zero]) hne
  rw [e.value_nsmul_right _ _ hy hfx] at hval
  have hfix (v : A.Points) (hv : N • v = 0) : s • v = v := by
    have h : torsionAction A p m s = 1 := MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hs m)
    exact congrArg (fun σ : Equiv.Perm (geomLayer A.Points p m) => (σ ⟨v,hv⟩).val) h
  have hn := e.value_natural s y _ hy hfx
  rw [hfix y hy, ← f.equivariant, hfix x.val hx] at hn
  exact fixed_power_root s _ hn.symm hval
    (pairing_pow_eq_one_of_additive_on_torsion e.value e.value_add y _ hy hfx) z hz

end Q473.Division
