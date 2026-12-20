import Vol473Root
import Vol473Unique
namespace Q473Plus.Cad

theorem transverseCoordinates {C D : Type} (σ : Equiv.Perm D) (e deg : C → ℕ)
    [∀ x, NeZero (e x)] (b : ℂ) (hb : b ≠ 0)
    (chart : D ≃ {p : (Σ x, Fin (deg x)) × ℂ // p.2 ^ e p.1.1 = b})
    (lift : ∀ a : D, ∃ f : ℝ → ℂ, ContinuousOn f (Set.Icc 0 1) ∧
      f 0 = (chart a).val.2 ∧
      (chart (σ a)).val = ((chart a).val.1, f 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ^ e (chart a).val.1.1 =
        Complex.exp (2 * Real.pi * Complex.I * t) * b) :
    ∃ (d : ∀ x, Fin (deg x) → D) (label : D → Σ x, Fin (deg x))
      (u : D → ℂ) (ζ : C → ℂ),
      (∀ x, IsPrimitiveRoot (ζ x) (e x)) ∧
      Function.Injective (fun a => (label a, u a)) ∧
      (∀ x k, label (d x k) = ⟨x,k⟩) ∧ (∀ x k, u (d x k) ≠ 0) ∧
      (∀ a, label (σ a) = label a) ∧
      (∀ a, u (σ a) = ζ (label a).1 * u a) ∧
      (∀ a, u a ^ e (label a).1 = b) := by
  have seed (x : C) : Complex.exp (Complex.log b / e x) ^ e x = b := by
    have hn : (e x : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (e x)
    rw [← Complex.exp_nat_mul, show (e x : ℂ) * (Complex.log b / e x) =
      Complex.log b by field_simp, Complex.exp_log hb]
  have nz (a : D) : (chart a).val.2 ≠ 0 := by
    intro h
    have hp := (chart a).property
    rw [h, zero_pow (NeZero.ne _)] at hp
    exact hb hp.symm
  refine ⟨fun x k => chart.symm ⟨(⟨x,k⟩, _), seed x⟩, fun a => (chart a).val.1,
    fun a => (chart a).val.2, fun x => Complex.exp (2 * Real.pi * Complex.I / e x),
    fun x => rootLift_primitive (NeZero.ne _), ?_, ?_, fun x k => nz _,
    ?_, ?_, fun a => (chart a).property⟩
  · intro a c h
    exact chart.injective (Subtype.ext h)
  · intro x k
    simp only [Equiv.apply_symm_apply]
  · intro a
    obtain ⟨f, _, _, h, _⟩ := lift a
    have hs := congrArg Prod.fst h
    exact hs
  · intro a
    obtain ⟨f, hf, hstart, hend, hp⟩ := lift a
    have he := NeZero.ne (e (chart a).val.1.1)
    have hn : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := by
      intro t ht h
      have v := hp t ht
      rw [h, zero_pow he] at v
      exact mul_ne_zero (Complex.exp_ne_zero _) hb v.symm
    have eq := pow_path_unique (Nat.pos_of_ne_zero he) hf
      (rootLift_continuous (e (chart a).val.1.1) (chart a).val.2).continuousOn hn
      (fun t _ => rootLift_ne_zero _ (nz a) t)
      (fun t ht => by rw [hp t ht, rootLift_pow he, (chart a).property])
      (hstart.trans (rootLift_zero _ _).symm)
    exact (congrArg Prod.snd hend).trans (eq.trans (rootLift_one _ _))

end Q473Plus.Cad
