import Q473Plus.Volume.RestrictionCharts

open Module
namespace Q473Plus.Cad
open Q473Plus.Volume

variable {k K P : Type} [Field k] [Field K] [Algebra k K]
  [AddCommGroup P] [Module k P]

structure LocalCoefficients (k K P : Type) [Field k] [Field K] [Algebra k K]
    [AddCommGroup P] [Module k P] where
  n : ℕ
  m : ℕ
  r : ℕ
  s : ℕ
  x : Fin r → K
  o : Fin r
  idx : Fin n → Fin r
  hx : x o ≠ 0
  hz : IsTranscendenceBasis k (fun l => x (idx l) / x o)
  hm : 0 < m
  g : P →ₗ[k] K
  hg : Function.Injective g
  u : Fin r → Fin s → K
  v : Fin r → Fin s → K
  cover : ∀ i, x i ≠ 0 → ∑ j, u i j * v i j = 1
  reg : ∀ i, x i ≠ 0 → ∀ j, u i j ∈ Algebra.adjoin k (Set.range fun l => x l / x i) ∧
    v i j ∈ Algebra.adjoin k (Set.range fun l => x l / x i)
  a : ∀ i j, P →ₗ[k] Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i))
  h : ∀ i j, Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i))
  heq : ∀ i j, x i ≠ 0 → v i j ≠ 0 → (h i j).val = x o / x i
  form : ∀ b : Basis (Fin n) K (KaehlerDifferential k K),
    (∀ i, KaehlerDifferential.D k K (x (idx i) / x o) = b i) →
    ∀ i j, x i ≠ 0 → v i j ≠ 0 →
    ∃ t : Fin n → K,
      (∀ l, t l ∈ Algebra.adjoin k (insert (v i j)⁻¹ (Set.range fun l => x l / x i))) ∧
      ∀ z, g z = (a i j z).val *
        (Matrix.of fun l q => b.repr (KaehlerDifferential.D k K (t q)) l).det ^ m

namespace LocalCoefficients
variable (D : LocalCoefficients k K P)

noncomputable def residues :=
  LinearMap.pi fun i : Fin D.r => LinearMap.pi fun j : Fin D.s =>
    (Ideal.Quotient.mkₐ k (Ideal.span {D.h i j})).toLinearMap.comp (D.a i j)

noncomputable def res : P →ₗ[k] LinearMap.range D.residues :=
  D.residues.rangeRestrict

theorem charts : RestrictionCharts k K (P := P) (H := ↥(LinearMap.range D.residues)) D.res := by
  refine RestrictionCharts.charts D.x D.o D.idx D.hx D.hz D.hm D.g D.hg D.u D.v
    D.cover D.reg ?_
  intro b hb i j hi hj
  obtain ⟨t, ht, coeff⟩ := D.form b hb i j hi hj
  refine ⟨t, D.a i j, D.h i j, ht, D.heq i j hi hj, coeff, ?_⟩
  intro z hz
  have he : D.residues z = 0 := congrArg Subtype.val hz
  exact congrFun (congrFun he i) j

theorem finiteRange [FiniteDimensional k P] :
    FiniteDimensional k (LinearMap.range D.residues) := by infer_instance

end LocalCoefficients
end Q473Plus.Cad
