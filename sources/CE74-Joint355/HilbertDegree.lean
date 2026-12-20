import HilbertTheta
import Q473Plus.Effect.HilbertArithmetic
import Q473Plus.Effect.StdHilbertValues

namespace Q473Plus.Effect.Payload
open Atlas RankTables RankTables.StandardChart

variable (V : Type) [AddCommGroup V]

abbrev HilbertTorsion (s : ℤ) := {x : V // s • x = 0}

/-- Contributions from the two projections and addition in the Segre bundle. -/
abbrev HilbertGraphKernel (s : ℤ) :=
  {p : V × V // s • p.1 + s • (p.1 + p.2) = 0 ∧
    s • p.2 + s • (p.1 + p.2) = 0}

def hilbertGraphKernelEquiv (s : ℤ) :
    HilbertGraphKernel V s ≃ HilbertTorsion V s × HilbertTorsion V (3*s) where
  toFun p := (⟨p.val.1 + (p.val.1 + p.val.2), by rw [smul_add]; exact p.property.1⟩,
    ⟨p.val.1, by
      obtain ⟨h,k⟩ := p.property
      rw [mul_smul]
      calc
        (3 : ℤ) • (s • p.val.1) =
            (s • p.val.1 + s • (p.val.1 + p.val.2)) +
            (s • p.val.1 + s • (p.val.1 + p.val.2)) -
            (s • p.val.2 + s • (p.val.1 + p.val.2)) := by rw [smul_add]; abel
        _ = 0 := by rw [h,k]; simp⟩)
  invFun q := ⟨(q.2.val,q.1.val - (q.2.val + q.2.val)), by
    have k := q.2.property
    rw [mul_smul] at k
    constructor
    · simp only [smul_add,smul_sub,q.1.property]
      abel
    · simp only [smul_add,smul_sub,q.1.property]
      trans -((3 : ℤ) • (s • q.2.val))
      · abel
      · rw [k,neg_zero]⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change p.val.1 + (p.val.1 + p.val.2) - (p.val.1 + p.val.1) = p.val.2
      abel
  right_inv q := by
    apply Prod.ext
    · apply Subtype.ext
      change q.2.val + (q.2.val + (q.1.val - (q.2.val + q.2.val))) = q.1.val
      abel
    · rfl

theorem hilbert_graph_kernel_degree {a : ℕ}
    (torsion : ∀ s : ℤ, 0 < s → (Nat.card (HilbertTorsion V s) : ℤ) = s^(2*a))
    (s : ℤ) (pos : 0 < s) :
    (Nat.card (HilbertGraphKernel V s) : ℤ) = (graphPolarMatrix s).det^(2*a) := by
  rw [Nat.card_congr (hilbertGraphKernelEquiv V s),Nat.card_prod,Nat.cast_mul,
    torsion s pos,torsion (3*s) (by positivity),← mul_pow,graph_polar_det]
  congr 1
  ring

theorem hilbert_same_power_values (m t : ℕ) (ht : 0 < t)
    (torsion : ∀ s : ℤ, 0 < s → (Nat.card (HilbertTorsion V s) : ℤ) = s^(2*(4*m)))
    (ambient graph : ℤ) (ha : 0 ≤ ambient) (hg : 0 ≤ graph)
    (rrA : ambient^2 = (Nat.card (HilbertTorsion V (2*(level m : ℤ)*t)) : ℤ))
    (rrG : graph^2 = (Nat.card (HilbertGraphKernel V (2*(level m : ℤ)*t)) : ℤ)) :
    ambient = (hilbertX m t : ℤ) ∧ graph = (hilbertG m t : ℤ) := by
  have hn : 0 < level m := Nat.zero_lt_of_lt (level_large m)
  have pos : 0 < 2*(level m : ℤ)*t := by positivity
  rw [torsion _ pos,mul_comm 2 (4*m),pow_mul] at rrA
  have eq := graph_euler hg (rrG.trans (hilbert_graph_kernel_degree V torsion _ pos))
  constructor
  · apply (sq_eq_sq₀ ha (by positivity)).mp
    simpa [hilbertX] using rrA
  · rw [show 2*(4*m) = 8*m by omega] at eq
    simpa [hilbertG] using eq

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HilbertGroup

theorem hilbert_fibre_power {A S D : Scheme.{0}} (h : A ⟶ S) (d : D ⟶ S)
    (a : pullback h h ⟶ A) (ha : a ≫ h = pullback.fst h h ≫ h)
    (z : S ⟶ A) (hz : z ≫ h = 𝟙 S)
    {L : Type} [Field L] (b : Spec (.of L) ⟶ S)
    (coords : V ≃ HilbertFibre h b)
    (zero : coords 0 = unitPoint z hz b)
    (add : ∀ x y, coords (x + y) = HilbertGroup.sum a ha (coords x) (coords y))
    (e : HilbertFibre h b ≃ HilbertFibre d b)
    (φ : A ⟶ D) (hφ : φ ≫ d = h) (N : ℕ)
    (hyperplane : ∀ x : HilbertFibre h b,
      (e (multiple a ha z hz x (2*N))).val = x.val ≫ φ)
    (t : ℕ) (x : V) :
    t • coords.symm (e.symm ⟨(coords x).val ≫ φ, by rw [Category.assoc,hφ,(coords x).property]⟩) =
      (2*(N : ℤ)*t) • x := by
  have pow (n : ℕ) : multiple a ha z hz (coords x) n = coords (n • x) := by
    induction n with
    | zero => rw [zero_smul,zero]; rfl
    | succ n ih => rw [multiple,ih, succ_nsmul,add]
  have hv : (⟨(coords x).val ≫ φ, by rw [Category.assoc,hφ,(coords x).property]⟩ :
      HilbertFibre d b) = e (coords ((2*N) • x)) := by
    rw [← pow]
    exact Subtype.ext (hyperplane (coords x)).symm
  rw [hv,Equiv.symm_apply_apply,Equiv.symm_apply_apply,← mul_smul,
    mul_comm t (2*N)]
  norm_cast

end Q473Plus.Effect.Payload
