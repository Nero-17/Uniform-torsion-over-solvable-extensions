import Mathlib

namespace Q473Plus.Cad

theorem idem_code {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    [Module.Finite R W] (J : Ideal R) [Finite (R ⧸ J)]
    {X : Type*} (F : X → W →ₗ[R] W) :
    ∃ s : Set X, s.Finite ∧ ∀ x, ∃ y ∈ s, ∀ w,
      F x w - F y w ∈ J • (⊤ : Submodule R W) := by
  classical
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := W)
  have expand (w : W) : ∃ c : Fin n → R, ∑ i, c i • v i = w := by
    have hw : w ∈ Submodule.span R (Set.range v) := by rw [hv]; trivial
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      exact ⟨fun j => if j = i then 1 else 0, by simp [ite_smul]⟩
    | zero => exact ⟨fun _ => 0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, rfl⟩ := ha
      obtain ⟨d, rfl⟩ := hb
      exact ⟨fun i => c i + d i, by simp [add_smul, Finset.sum_add_distrib]⟩
    | smul r a _ ha =>
      obtain ⟨c, rfl⟩ := ha
      exact ⟨fun i => r * c i, by simp [mul_smul, Finset.smul_sum]⟩
  choose c hc using expand
  let code (x : X) (i j : Fin n) := Ideal.Quotient.mk J (c (F x (v i)) j)
  choose rep hrep using fun z : Set.range code => z.property
  refine ⟨Set.range rep, Set.finite_range rep, fun x => ?_⟩
  let z : Set.range code := ⟨code x, x, rfl⟩
  refine ⟨rep z, ⟨z, rfl⟩, fun w => ?_⟩
  have he : code x = code (rep z) := (hrep z).symm
  have hgen (i : Fin n) : F x (v i) - F (rep z) (v i) ∈ J • (⊤ : Submodule R W) := by
    rw [← hc (F x (v i)), ← hc (F (rep z) (v i)), ← Finset.sum_sub_distrib]
    apply Submodule.sum_mem
    intro j _
    rw [← sub_smul]
    exact Submodule.smul_mem_smul (Ideal.Quotient.eq.mp (congrFun (congrFun he i) j))
      (Submodule.mem_top : v j ∈ (⊤ : Submodule R W))
  rw [← hc w, map_sum, map_sum, ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro i _
  rw [map_smul, map_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ (hgen i)

end Q473Plus.Cad
