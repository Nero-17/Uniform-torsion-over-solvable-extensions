import Q473Plus.Effect.ProjectiveSections
import Q473Plus.Effect.ExtractRatios
import Q473Plus.Effect.FullImageDimension
namespace Q473Plus.Effect.Atlas
open Module Q473Plus.Effect.Payload
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n r s m : ℕ}

def pluriRatios (S : Set K) (d : K) : Set K := {z | ∃ a ∈ S, z = a / d}

theorem ratio_basis (hn : Algebra.trdeg k K = n) (S : Set K) (d : K)
    (hd : d ∈ S) (hne : d ≠ 0)
    (big : Algebra.trdeg k (IntermediateField.adjoin k (pluriRatios S d)) = n) :
    ∃ a : Option (Fin n) → K, a none ≠ 0 ∧ (∀ i, a i ∈ S) ∧
      IsTranscendenceBasis k (fun i => a (some i) / a none) := by
  obtain ⟨z,hz,h⟩ := extract_ratios (pluriRatios S d) hn (algebraic_full_dimension _ hn big)
  choose f hf he using (show ∀ i, ∃ a ∈ S, z i = a / d from h)
  refine ⟨fun i => i.elim d f, hne, ?_, ?_⟩
  · intro i
    cases i with
    | none => exact hd
    | some i => exact hf i
  · change IsTranscendenceBasis k (fun i => f i / d)
    rwa [← show z = fun i => f i / d from funext he]

theorem projective_of_linear_system [CharZero k] (hn : Algebra.trdeg k K = n)
    (hm : 0 < m) (S : Set K) (d : K) (hd : d ∈ S) (hne : d ≠ 0)
    (big : Algebra.trdeg k (IntermediateField.adjoin k (pluriRatios S d)) = n)
    (b₀ : Basis (Fin n) K (KaehlerDifferential k K))
    (x : Fin r → K) (hx : ∃ i, x i ≠ 0)
    (u v : Fin r → Fin s → K)
    (cover : ∀ i, x i ≠ 0 → ∑ j, u i j * v i j = 1)
    (reg : ∀ i, x i ≠ 0 → ∀ j, u i j ∈ Algebra.adjoin k (Set.range fun l => x l / x i) ∧
      v i j ∈ Algebra.adjoin k (Set.range fun l => x l / x i))
    (localForms : ∀ i j, x i ≠ 0 → v i j ≠ 0 →
      ∃ t : Fin n → K,
        (∀ l, t l ∈ Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i))) ∧
        ∀ a ∈ S, ∃ w ∈ Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i)),
          a = w * (b₀.det (fun h => KaehlerDifferential.D k K (t h))) ^ m) :
    ProjectiveSections k K := by
  obtain ⟨a,ha,hs,hz⟩ := ratio_basis hn S d hd hne big
  obtain ⟨b,hb⟩ := differential_basis hz
  let scale := (b.det b₀)^m
  have nz : scale ≠ 0 := pow_ne_zero _ (b.isUnit_det b₀).ne_zero
  refine ProjectiveSections.ofCharts _ hz hm (fun l => a l * scale) (mul_ne_zero ha nz)
    (fun i => (mul_div_mul_right _ _ nz).symm) x hx u v cover reg ?_
  intro b' hb' i j hi hj
  have same : b' = b := by ext l; exact (hb' l).symm.trans (hb l)
  subst b'
  obtain ⟨t,ht,h⟩ := localForms i j hi hj
  choose w hw he using fun l => h (a l) (hs l)
  refine ⟨t,w,ht,hw,?_⟩
  intro l
  let dt := fun h => KaehlerDifferential.D k K (t h)
  have e : b.det b₀ * b₀.det dt = b.det dt := by
    simp only [Basis.det_apply,← Matrix.det_mul,Basis.toMatrix_mul_toMatrix]
  change a l * (b.det b₀)^m = w l * (b.det dt)^m
  rw [he,← e,mul_pow]
  unfold dt
  ring
end Q473Plus.Effect.Atlas
