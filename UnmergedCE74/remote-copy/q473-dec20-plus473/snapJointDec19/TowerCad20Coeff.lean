import Mathlib
namespace Q473Plus.Cad

variable {K L X ι : Type*} [Field K] [Field L] [Algebra K L]

theorem density_of_extension_span
    (b : Module.Basis ι K L) (s : Set X) (P : Submodule K (X → K))
    (hdense : ∀ g ∈ P, (∀ x ∈ s, g x = 0) → ∀ x, g x = 0)
    (f : X → L)
    (hf : f ∈ Submodule.span L
      ((fun g : X → K => fun x => algebraMap K L (g x)) '' (P : Set (X → K))))
    (hzero : ∀ x ∈ s, f x = 0) :
    ∀ x, f x = 0 := by
  have aux : ∀ c : L, ∀ i, (fun x => b.repr (c * f x) i) ∈ P := by
    clear hzero
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨u, hu, rfl⟩ := hg
      intro c i
      have heq :
          (fun x => b.repr (c * algebraMap K L (u x)) i) =
            (b.repr c i) • u := by
        funext x
        rw [mul_comm, ← Algebra.smul_def, map_smul]
        simp [mul_comm]
      rw [heq]
      exact P.smul_mem _ hu
    | zero =>
      intro c i
      simp only [Pi.zero_apply, mul_zero, map_zero, Finsupp.zero_apply]
      exact P.zero_mem
    | add g h _ _ hg hh =>
      intro c i
      simp only [Pi.add_apply, mul_add, map_add, Finsupp.add_apply]
      exact P.add_mem (hg c i) (hh c i)
    | smul a g _ hg =>
      intro c i
      simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using hg (c * a) i
  intro x
  apply b.repr.injective
  ext i
  have hi := hdense _ (aux 1 i) (by intro y hy; simp [hzero y hy]) x
  simpa using hi

end Q473Plus.Cad
