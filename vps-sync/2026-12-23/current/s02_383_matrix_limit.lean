import Q473Plus.Exact.FreeDynkin
import s02_383_term_depth
import s02_383_half_bracket

namespace Q473.MatrixLimit383
open Filter Topology NormedSpace Q473Plus.Exact Q473Plus.Cad

variable {p : ℕ} [Fact p.Prime] {A : Type} [NormedRing A]
    [NormedAlgebra ℚ_[p] A] [Module ℤ_[p] A] [CompleteSpace A]

theorem matrix_limit (hr : 0 < (expSeries ℚ_[p] A).radius)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (br : ∀ x y, B x y = x*y-y*x)
    (ref : FreeLieReferences p) (D : ℤ → AddSubgroup A) (anti : Antitone D)
    (closed : ∀ k, IsClosed (D k : Set A)) (b : ℤ)
    (loss : ∀ r s : ℤ, ∀ u ∈ D r, ∀ v ∈ D s, B u v ∈ D (r+s-b))
    (scale : ∀ c : ℚ_[p], c ≠ 0 → ∀ r : ℤ, ∀ z ∈ D r, c • z ∈ D (r+c.valuation)) :
    ∃ U ∈ 𝓝 (0 : A), ∀ d : ℤ, b+4 ≤ d → ∀ x ∈ U, ∀ y ∈ U,
      (x ∈ D d → y ∈ D d →
        matrixLog hr (exp x * exp y * exp (-x) * exp (-y)) - (x*y-y*x) ∈ D (3*d-9-2*b)) ∧
      (x ∈ D (2*d-b) → y ∈ D (2*d-b) →
        matrixLog hr (exp x * exp y) - (x+y) ∈ D (4*d-6-3*b)) := by
  obtain ⟨F,G,h⟩ := matrixRemainder hr
  obtain ⟨hf,hg⟩ := free_dynkin hr B br ref F G h
  obtain ⟨U,hU,series⟩ := pairNeighborhood
    (fun x y => HasSum (fun k => F k fun _ => (x,y)) (matrixLog hr (exp x * exp y) -
      (x + y + (2 : ℚ_[p])⁻¹ • (x*y-y*x))) ∧
      HasSum (fun k => G k fun _ => (x,y))
        (matrixLog hr (exp x * exp y * exp (-x) * exp (-y)) - (x*y-y*x))) h
  refine ⟨U,hU,?_⟩
  intro d hd x hux y huy
  have bound (P : FormalMultilinearSeries ℚ_[p] (A × A) A) (hp : dynkinExpansion B P)
      (a : ℤ) (ha : b+4 ≤ a) (hx : x ∈ D a) (hy : y ∈ D a)
      (z : A) (hs : HasSum (fun n => P n fun _ => (x,y)) z) :
      z ∈ D (3*a-9-2*b) := by
    obtain ⟨count,word,hw⟩ := hp
    apply (closed (3*a-9-2*b)).mem_of_tendsto hs
    apply Filter.Eventually.of_forall
    intro t
    apply (D _).sum_mem
    intro n _
    change P n (fun _ => (x,y)) ∈ D (3*a-9-2*b)
    rw [hw x y n]
    apply (D _).sum_mem
    intro i _
    have hn : (3 : ℤ) ≤ n := by exact_mod_cast (word n i).degree
    have le : 3*a-9-2*b ≤ (n : ℤ)*a - 3*n - ((n : ℤ)-1)*b := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hn)
        (show 0 ≤ a-b-3 by omega)]
    exact anti le (Q473.TermDepth383.term_depth D anti B b a loss scale x y hx hy (word n i))
  obtain ⟨sf,sg⟩ := series x hux y huy
  constructor
  · intro hx hy
    exact bound G hg d hd hx hy _ sg
  · intro hx hy
    have hz := bound F hf (2*d-b) (by omega) hx hy _ sf
    have hz' := anti (show 4*d-6-3*b ≤ 3*(2*d-b)-9-2*b by omega) hz
    have hb : ∀ r s : ℤ, ∀ u ∈ D r, ∀ v ∈ D s, u*v-v*u ∈ D (r+s-b) := by
      intro r s u hu v hv
      rw [← br]
      exact loss r s u hu v hv
    have result := (Q473.CE74.HalfBracket383.half_bracket D anti d b hb scale x y _ hx hy hz').2
    rw [show matrixLog hr (exp x * exp y) - (x+y) =
      (2 : ℚ_[p])⁻¹ • (x*y-y*x) + (matrixLog hr (exp x * exp y) -
        (x+y+(2 : ℚ_[p])⁻¹ • (x*y-y*x))) by abel]
    exact result

#print axioms matrix_limit
end Q473.MatrixLimit383
