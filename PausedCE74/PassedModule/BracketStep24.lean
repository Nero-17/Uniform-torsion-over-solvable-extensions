import BracketLimit24
import DerivedComm24
namespace Q473Plus.Lie.Grid.Model
open Matrix Filter Topology
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime]

theorem bracket_step24
    (a b : ℕ → (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (A B : ℕ → Matrix (Fin d) (Fin d) ℤ_[p])
    (r s : ℕ → ℕ)
    {X Y : Matrix (Fin d) (Fin d) ℤ_[p]}
    (ha : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop (𝓝 1))
    (hA : Tendsto A atTop (𝓝 X)) (hB : Tendsto B atTop (𝓝 Y))
    (ea : ∀ m, (a m).val - 1 = (p : ℤ_[p]) ^ r m • A m)
    (eb : ∀ m, (b m).val - 1 = (p : ℤ_[p]) ^ s m • B m) :
    ∃ C : ℕ → Matrix (Fin d) (Fin d) ℤ_[p],
      Tendsto (fun m => ⁅a m, b m⁆) atTop (𝓝 1) ∧
      Tendsto C atTop (𝓝 (X * Y - Y * X)) ∧
      ∀ m, (⁅a m, b m⁆).val - 1 = (p : ℤ_[p]) ^ (r m + s m) • C m := by
  obtain ⟨hc,hC⟩ := bracket_limit24 ha hb hA hB
  refine ⟨_, hc, hC, ?_⟩
  intro m
  exact scaled_commutator24 (a m) (b m) (A m) (B m) (r m) (s m) (ea m) (eb m)

end Q473Plus.Lie.Grid.Model
