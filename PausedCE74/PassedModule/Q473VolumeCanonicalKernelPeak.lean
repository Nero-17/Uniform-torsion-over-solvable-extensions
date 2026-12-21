import Q473VolumeGenericHilbert
import Q473Plus.Effect.FixedCanonical

open CategoryTheory AlgebraicGeometry Module Filter Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Effect.Payload

theorem volume_canonical_kernel_peak {ι : Type} {r : ℕ} (m : ℕ → ℕ)
    (Y : ∀ k, Resolution ι (m k))
    {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of ℂ)) (D : X.Modules)
    (canonical : fixedCanonical π D)
    (tr : letI := baseField π
          Algebra.trdeg ℂ X.functionField = (r+1 : ℕ))
    (e : ∀ k, stalkSpace (linePower D (m k)) (genericPoint X) ≃ₗ[X.functionField] X.functionField)
    (sectionOf : ∀ k, (Y k).regular → Γ(linePower D (m k), ⊤))
    {F : Type} [Field F] [Algebra ℂ F] (P : ℕ → Submodule ℂ F)
    {L : ℕ → Type} [∀ k, AddCommGroup (L k)] [∀ k, Module ℂ (L k)]
    (g : ∀ k, L k →ₗ[ℂ] P k) (hg : ∀ k, Function.Injective (g k))
    (pull : ∀ k, P k →ₗ[ℂ] (Y k).M) (regular : ∀ k t, pull k t ∈ (Y k).regular)
    (incl : F →+* X.functionField) (read : ∀ k, (Y k).M → X.functionField)
    (unit : ℕ → X.functionFieldˣ)
    (compat : ∀ k t, read k (pull k t) = (unit k : X.functionField) * incl t.val)
    {A B : ℕ → Type} [∀ k, AddCommGroup (A k)] [∀ k, Module ℂ (A k)]
    [∀ k, AddCommGroup (B k)] [∀ k, Module ℂ (B k)]
    (H : ∀ k, MemberRestriction (A k) (B k))
    (p : Polynomial ℝ) (hd : p.natDegree ≤ r)
    (hilbert : ∀ᶠ k in atTop, (finrank ℂ (H k).Ample : ℝ) = p.eval (m k : ℝ))
    (hm : Tendsto m atTop atTop) (degree : ℕ) (hdg : 0 < degree)
    (c : ℝ) (hc : 0 < c)
    (peak : ∀ᶠ k in atTop, c < ((r+1).factorial : ℝ) / (m k : ℝ)^(r+1) *
      finrank ℂ (L k) / degree) :
    letI := baseField π
    ∀ germ : ∀ k, (Y k).regular →ₗ[ℂ] X.functionField,
      (∀ k s, germ k s = e k (genericValue (linePower D (m k)) (sectionOf k s))) →
      (∀ k t, germ k ⟨pull k t, regular k t⟩ = read k (pull k t)) →
      ∀ embed : ∀ k, LinearMap.range (germ k) →ₗ[ℂ] B k,
      (∀ k (h : LinearMap.range (germ k)), h.val ≠ 0 → (H k).restrict (embed k h) = 0 →
        IntermediateField.adjoin ℂ
          (Set.range fun t : LinearMap.range (germ k) => t.val / h.val) = ⊤) →
      ∃ K, fixedCanonical π K ∧ ratioDimension π K = (r+1 : ℕ) := by
  letI := baseField π
  intro germ eval agree embed generate
  have growth : ∀ C : ℝ, ∀ N : ℕ, ∃ k ≥ N, 0 < m k ∧
      C < (finrank ℂ (L k) : ℝ) / (m k : ℝ)^r := by
    intro C N
    have hd' : 0 < (degree : ℝ) := by exact_mod_cast hdg
    have hf : 0 < ((r+1).factorial : ℝ) := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt (C * ((r+1).factorial : ℝ) / (c * degree))
    obtain ⟨k, hk, hmk, hpeak⟩ := ((eventually_ge_atTop N).and
      ((hm.eventually (eventually_ge_atTop (M+1))).and peak)).exists
    have pos : 0 < m k := by omega
    have hlt : (M : ℝ) < m k := by exact_mod_cast (show M < m k by omega)
    have hC := (div_lt_iff₀ (mul_pos hc hd')).mp (hM.trans hlt)
    rw [lt_div_iff₀ hd', div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < (m k : ℝ)^(r+1))] at hpeak
    refine ⟨k, hk, pos, (lt_div_iff₀ (by positivity : 0 < (m k : ℝ)^r)).mpr ?_⟩
    apply lt_of_mul_lt_mul_left _ hf.le
    calc
      _ = (C * ((r+1).factorial : ℝ)) * (m k : ℝ)^r := by ring
      _ < ((m k : ℝ) * (c * degree)) * (m k : ℝ)^r :=
        mul_lt_mul_of_pos_right hC (by positivity)
      _ = c * degree * (m k : ℝ)^(r+1) := by rw [pow_succ]; ring
      _ < _ := hpeak
  exact ⟨D, canonical, volume_generic_hilbert m Y π D tr e sectionOf P g hg pull
    regular incl read unit compat H p hd hilbert growth germ eval agree embed generate⟩

#print axioms volume_canonical_kernel_peak
end Q473Plus.Effect.Payload
