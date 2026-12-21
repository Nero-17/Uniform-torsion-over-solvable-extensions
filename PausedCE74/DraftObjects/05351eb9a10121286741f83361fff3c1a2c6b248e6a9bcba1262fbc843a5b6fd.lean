import ITateProd

namespace Q473Plus.Cad.Fiber7
open Q473.ITateProd

variable (p : ℕ) [Fact p.Prime] (M N : Type*)
  [AddCommGroup M] [AddCommGroup N] [Module ℤ_[p] M] [Module ℤ_[p] N]

noncomputable def geo35Split :
    tower ℤ_[p] p (Fin 4 → M × N) ≃ₗ[ℤ_[p]]
      (Fin 4 → tower ℤ_[p] p M × tower ℤ_[p] p N) :=
  zarhinEquiv ℤ_[p] p M N

@[simp] theorem geo35_fst (x : tower ℤ_[p] p (Fin 4 → M × N)) (i : Fin 4) (n : ℕ) :
    (geo35Split p M N x i).1.val n = (x.val n i).1 := rfl

@[simp] theorem geo35_snd (x : tower ℤ_[p] p (Fin 4 → M × N)) (i : Fin 4) (n : ℕ) :
    (geo35Split p M N x i).2.val n = (x.val n i).2 := rfl

@[simp] theorem geo35_inverse (y : Fin 4 → tower ℤ_[p] p M × tower ℤ_[p] p N)
    (n : ℕ) (i : Fin 4) :
    ((geo35Split p M N).symm y).val n i = ((y i).1.val n, (y i).2.val n) := rfl

theorem geo35_scalar (a : ℤ_[p]) (x : tower ℤ_[p] p (Fin 4 → M × N)) :
    geo35Split p M N (a • x) = a • geo35Split p M N x :=
  (geo35Split p M N).map_smul a x

theorem geo35_inverse_scalar (a : ℤ_[p])
    (y : Fin 4 → tower ℤ_[p] p M × tower ℤ_[p] p N) :
    (geo35Split p M N).symm (a • y) = a • (geo35Split p M N).symm y :=
  (geo35Split p M N).symm.map_smul a y

end Q473Plus.Cad.Fiber7
