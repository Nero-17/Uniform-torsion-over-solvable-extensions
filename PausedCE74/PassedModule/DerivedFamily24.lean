import BracketStep24
import BracketLimit24
import DerivedDifference24
namespace Q473Plus.Lie.Grid.Model
open Matrix Filter Topology
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime]

def normalizedFamily24 (D : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (X : Matrix (Fin d) (Fin d) ℤ_[p]) : Prop :=
  ∃ (u : ℕ → (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (A : ℕ → Matrix (Fin d) (Fin d) ℤ_[p]) (r : ℕ → ℕ),
    (∀ n, u n ∈ D) ∧ (∀ n, (u n).val - 1 = (p : ℤ_[p]) ^ r n • A n) ∧
    Tendsto u atTop (𝓝 1) ∧ Tendsto A atTop (𝓝 X)

def bracketWords24 (L : Set (Matrix (Fin d) (Fin d) ℤ_[p])) :
    ℕ → Set (Matrix (Fin d) (Fin d) ℤ_[p])
  | 0 => L
  | h+1 => {Z | ∃ X ∈ bracketWords24 L h, ∃ Y ∈ bracketWords24 L h, X * Y - Y * X = Z}

theorem derived_family24 (D : ℕ → Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (step : ∀ n, D (n+1) = (⁅D n, D n⁆ : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ).topologicalClosure)
    (L : Set (Matrix (Fin d) (Fin d) ℤ_[p]))
    (base : ∀ X ∈ L, normalizedFamily24 (D 0) X) :
    ∀ h, ∀ X ∈ bracketWords24 L h, normalizedFamily24 (D h) X := by
  intro h
  induction h with
  | zero => exact base
  | succ h ih =>
    intro Z hZ
    rw [bracketWords24] at hZ
    obtain ⟨X,hX,Y,hY,rfl⟩ := hZ
    obtain ⟨a,A,r,ma,ea,ha,hA⟩ := ih X hX
    obtain ⟨b,B,s,mb,eb,hb,hB⟩ := ih Y hY
    obtain ⟨C,hc,hC,ec⟩ := bracket_step24 a b A B r s ha hb hA hB ea eb
    refine ⟨fun n => ⁅a n,b n⁆, C, fun n => r n + s n, ?_, ec, hc, hC⟩
    intro n
    exact derived_commutator_closed24 D h step (a n) (b n) (ma n) (mb n)

theorem derived_span_zero24 (D : Subgroup (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (W L : Set (Matrix (Fin d) (Fin d) ℤ_[p]))
    (families : ∀ X ∈ W, normalizedFamily24 D X)
    (deep : ∀ X ∈ L, ∃ m : ℕ, (p : ℤ_[p]) ^ m • X ∈ Submodule.span ℤ_[p] W)
    (none : ∀ x : Fin d → ℤ_[p], (∀ X ∈ L, X *ᵥ x = 0) → x = 0)
    (x : Fin d → ℤ_[p]) (fixed : ∀ u ∈ D, u.val *ᵥ x = x) : x = 0 := by
  apply none x
  intro X hX
  obtain ⟨m, hm⟩ := deep X hX
  apply scaled_ann_cancel24 X x m
  refine matrix_span_ann24 W x ?_ _ hm
  intro Y hY
  obtain ⟨u,A,r,mem,diff,_,lim⟩ := families Y hY
  exact derived_difference_ann24 D x fixed Y A (fun n => ⟨u n, mem n, r n, diff n⟩) lim

end Q473Plus.Lie.Grid.Model
