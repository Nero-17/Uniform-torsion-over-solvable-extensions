import Q473Plus.Lie.GridPower
namespace Q473Plus.Lie.Grid.Model
open Matrix NormedSpace Q473Plus.Exact
theorem logGrid_continuous {p m : ℕ} [Fact p.Prime] {T : Type} [NormedRing T]
    [NormedAlgebra ℚ_[p] T] [CompleteSpace T]
    (ι : Mat m p →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ b : Mat m p, ι ((p : ℤ_[p])^2 • b) ∈ Metric.eball (0 : T)
      (expSeries ℚ_[p] T).radius)
    (U : Subgroup (Mat m p)ˣ)
    (logs : ∀ g : U, ∃ x : Mat m p, (∃ a, x = (p : ℤ_[p])^2 • a) ∧
      exp (ι x) = ι g.val.val) :
    ∃ X : U → Mat m p, Continuous X ∧ (∀ g, ∃ a, X g = (p : ℤ_[p])^2 • a) ∧
      ∀ g, exp (ι (X g)) = ι g.val.val := by
  let F : Mat m p → T := fun a => exp (ι ((p : ℤ_[p])^2 • a))
  have ct : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro a
    have cs : Continuous (fun b : Mat m p => (p : ℤ_[p])^2 • b) :=
      continuous_id.const_smul ((p : ℤ_[p])^2)
    have cc : Continuous (fun b : Mat m p => ι ((p : ℤ_[p])^2 • b)) := cont.comp cs
    have ce : ContinuousAt (exp : T → T) (ι ((p : ℤ_[p])^2 • a)) :=
      (analyticAt_exp_of_mem_ball _ (small a)).continuousAt
    exact ce.comp (f := fun b : Mat m p => ι ((p : ℤ_[p])^2 • b)) cc.continuousAt
  have fi : Function.Injective F := by
    intro a b e
    have h := log_intertwine (small a) (small b) (a := 1) (by rw [one_mul,mul_one]; exact e)
    rw [one_mul,mul_one] at h
    exact smul_right_injective (Mat m p) (pow_ne_zero 2 (NeZero.ne (p : ℤ_[p]))) (inj h)
  letI : CompactSpace (Mat m p) := isCompact_univ_iff.mp (Submodule.isCompact_of_fg (Module.Finite.fg_top (R := ℤ_[p]) (M := Mat m p)))
  have emb : Topology.IsEmbedding F := (ct.isClosedEmbedding fi).isEmbedding
  have ex (g : U) : ∃ a, F a = ι g.val.val := by
    obtain ⟨x,⟨a,rfl⟩,hx⟩ := logs g
    exact ⟨a,hx⟩
  choose a ha using ex
  have ca : Continuous a := by
    apply emb.continuous_iff.mpr
    rw [show F ∘ a = fun g : U => ι g.val.val from funext ha]
    exact cont.comp (show Continuous (fun g : U => g.val.val) by fun_prop)
  exact ⟨fun g => (p : ℤ_[p])^2 • a g,ca.const_smul ((p : ℤ_[p])^2),fun g => ⟨a g,rfl⟩,ha⟩
end Q473Plus.Lie.Grid.Model
