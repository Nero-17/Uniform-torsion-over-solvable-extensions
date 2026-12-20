import ExactJoinLie19Generic
import ExactJoinLie19ListLift
import ExactJoinLie19Uniform

namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas Q473Plus.Lie.Greenberg Greenberg.RawOps MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {σ : Type} [Fintype σ] [DecidableEq σ] [Encodable σ]

theorem treePrecision_spec (gen : GenericMinors σ) (base : List (Formula ℤ σ)) :
    0 < treePrecision gen base ∧
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), 0 < n → ∀ x : σ → ℤ_[p],
      (∀ f ∈ base, (p : ℤ_[p])^(treePrecision gen base*n) ∣ intEval x (poly id f)) →
      ∃ y, (∀ i, (p : ℤ_[p])^n ∣ y i - x i) ∧
        ∀ f ∈ base, intEval y (poly id f) = 0 := by
  have hh := uniform_precision ops_models checkMinor_iff
    (fun _ _ d _ => readMinor_onto ops_models d) base
    (fun F _ hp => generic_check F hp (gen F hp))
  refine ⟨hh.1,?_⟩
  intro p inst n hn x hx
  let near := fun s : ℕ => fun a b : σ → ℤ_[p] => ∀ i, (p : ℤ_[p])^s ∣ b i - a i
  refine hh.2 p (σ → ℤ_[p]) intEval near ?_ ?_ n hn x hx
  · intro r s a b hrs hab i
    exact (pow_dvd_pow _ hrs).trans (hab i)
  · intro F z d hd
    obtain ⟨G,q,cols,w⟩ := d
    obtain ⟨sub,hz,idn⟩ := (chartTruth_iff _ _ _).mp hd
    refine ⟨G.toFinset,fun a ha => sub a (List.mem_toFinset.mp ha),q,minorValue G cols,hz,
      ?_,?_,?_⟩
    · intro s a b hab
      exact dvd_sub_comm.mp (intEval_close q s a b hab)
    · intro a ha
      obtain ⟨u,_,hu⟩ := idn a ha
      exact ⟨u,hu⟩
    · exact list_lift G cols

end Q473Plus.Lie.Grid
