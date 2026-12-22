import Q473Plus.BaseChange
import Q473Plus.Cad.ReductionTopology
namespace Q473Plus.Cad
open Matrix Set
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
local notation "U" => GeneralLinearGroup I ℤ_[p]

theorem conjugacy_from_levels {X : Type} (f g : X → U)
    (levels : ∀ n, ∃ b : U, ∀ x,
      reduceAt (⊤ : Subgroup U) n ⟨b * f x * (g x * b)⁻¹, trivial⟩ = 1) :
    ∃ b : U, ∀ x, b * f x = g x * b := by
  let _ : CompactSpace (Matrix I I ℤ_[p]) := inferInstanceAs (CompactSpace (I → I → ℤ_[p]))
  let _ : CompactSpace U := inferInstanceAs (CompactSpace (Matrix I I ℤ_[p])ˣ)
  let H : Subgroup U := ⊤
  let delta : X → U → H := fun x b => ⟨b * f x * (g x * b)⁻¹,trivial⟩
  have cont (x : X) : Continuous (delta x) :=
    (show Continuous (fun b : U => b * f x * (g x * b)⁻¹) by fun_prop).subtype_mk _
  let C := fun n : ℕ => {b : U | ∀ x, delta x b ∈ (reduceAt H n).ker}
  have cl (n : ℕ) : IsClosed (C n) := by
    rw [show C n = ⋂ x, (delta x) ⁻¹' ((reduceAt H n).ker : Set H) by ext; simp [C]]
    exact isClosed_iInter fun x => (reduceAt_closed H n 1).preimage (cont x)
  obtain ⟨b,hb⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n _ hb x => reduceAt_anti H (Nat.le_succ n) (hb x))
    (fun n => levels n) (cl 0).isCompact cl
  refine ⟨b,fun x => mul_inv_eq_one.mp ?_⟩
  exact congrArg Subtype.val (reduceAt_sep H (delta x b) (fun n => Set.mem_iInter.mp hb n x))

end Q473Plus.Cad
