import Mathlib

namespace Q473Plus.Exact
open Matrix
variable {p : ℕ} [Fact p.Prime]

private theorem action_span411 {X Y H : Type} [AddCommGroup X] [Module ℚ_[p] X]
    [AddCommGroup Y] [Module ℚ_[p] Y] (g : H → X) (L : X →ₗ[ℚ_[p]] Y)
    (P : Submodule ℚ_[p] Y) (hg : ∀ t, L (g t) ∈ P)
    {x : X} (hx : x ∈ Submodule.span ℚ_[p] (Set.range g)) : L x ∈ P := by
  have h : Submodule.span ℚ_[p] (Set.range g) ≤ P.comap L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact hg t
  exact h hx

variable {N I S J K : Type} [Fintype N] [DecidableEq N] [Fintype I]
    [DecidableEq I] [Finite S] [Fintype J] [Fintype K]

set_option maxHeartbeats 900000 in
theorem action_blocks411 (A : I → Type) [∀ i, AddCommGroup (A i)]
    [∀ i, Module ℚ_[p] (A i)]
    (B : ∀ i, A i →ₗ[ℚ_[p]] (N → ℚ_[p]) →ₗ[ℚ_[p]] (N → ℚ_[p]))
    (U : Matrix N N ℚ_[p]) (T : N → Finset I)
    (w : S → J → ∀ i, A i) (f : K → N → ℚ_[p])
    (hw : ∀ s, Submodule.span ℚ_[p] (Set.range (w s)) = ⊤)
    (hf : Submodule.span ℚ_[p] (Set.range f) = ⊤)
    (active : ∀ j, ∀ i ∈ T j, Pi.single j (1 : ℚ_[p]) ∈
      Submodule.span ℚ_[p] (Set.range fun t : A i × (N → ℚ_[p]) =>
        U *ᵥ B i t.1 t.2)) :
    ∀ s j, ∀ i ∈ T j, ∃ c : J × K → ℚ_[p], ∀ l,
      ∑ k, c k • (U *ᵥ B l (w s k.1 l) (f k.2)) =
        if l = i then Pi.single j (1 : ℚ_[p]) else 0 := by
  intro s j i hi
  let d : J × K → I → N → ℚ_[p] :=
    fun k l => U *ᵥ B l (w s k.1 l) (f k.2)
  let P := Submodule.span ℚ_[p] (Set.range d)
  have full (x : ∀ l, A l) (y : N → ℚ_[p]) :
      (fun l => U *ᵥ B l (x l) y) ∈ P := by
    let L : (∀ l, A l) →ₗ[ℚ_[p]] (I → N → ℚ_[p]) :=
      LinearMap.pi fun l => U.mulVecLin.comp (((B l).flip y).comp (LinearMap.proj l))
    have hx : x ∈ Submodule.span ℚ_[p] (Set.range (w s)) := by rw [hw]; trivial
    refine action_span411 (w s) L P (fun a => ?_) hx
    let R : (N → ℚ_[p]) →ₗ[ℚ_[p]] (I → N → ℚ_[p]) :=
      LinearMap.pi fun l => U.mulVecLin.comp (B l (w s a l))
    have hy : y ∈ Submodule.span ℚ_[p] (Set.range f) := by rw [hf]; trivial
    refine action_span411 f R P (fun b => ?_) hy
    exact Submodule.subset_span ⟨(a,b),rfl⟩
  let ins := LinearMap.single ℚ_[p] (fun _ : I => N → ℚ_[p]) i
  have separated : ins (Pi.single j (1 : ℚ_[p])) ∈ P := by
    refine action_span411 (fun t : A i × (N → ℚ_[p]) => U *ᵥ B i t.1 t.2)
      ins P ?_ (active j i hi)
    rintro ⟨x,y⟩
    have e : ins (U *ᵥ B i x y) =
        (fun l => U *ᵥ B l ((LinearMap.single ℚ_[p] A i x) l) y) := by
      funext l
      by_cases h : l = i
      · subst l
        simp [ins, LinearMap.single_apply]
      · simp [ins, LinearMap.single_apply, Pi.single_eq_of_ne h, h]
    rw [e]
    exact full (LinearMap.single ℚ_[p] A i x) y
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ_[p]).mp
    (show ins (Pi.single j (1 : ℚ_[p])) ∈ Submodule.span ℚ_[p] (Set.range d) from separated)
  refine ⟨c,fun l => ?_⟩
  simpa only [Finset.sum_apply, Pi.smul_apply, d, ins, LinearMap.single_apply,
    Pi.single_apply] using congrFun hc l

end Q473Plus.Exact
