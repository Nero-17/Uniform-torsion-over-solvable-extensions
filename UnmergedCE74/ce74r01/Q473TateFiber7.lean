import ITateProd

namespace Q473Plus.Cad.Fiber7
open Q473.ITateProd

variable (p : ℕ) {M N : Type*} [AddCommGroup M] [AddCommGroup N]

abbrev level (M : Type*) [AddCommGroup M] (n : ℕ) :=
  {x : M // p ^ n • x = 0}

def step (n : ℕ) (x : level p M (n+1)) : level p M n :=
  ⟨p • x.val, by rw [← mul_smul, ← pow_succ]; exact x.property⟩

def transport (e : M ≃+ N) (n : ℕ) : level p M n ≃ level p N n where
  toFun x := ⟨e x.val, by rw [← map_nsmul, x.property, map_zero]⟩
  invFun x := ⟨e.symm x.val, by rw [← map_nsmul, x.property, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)

theorem step_transport (e : M ≃+ N) (n : ℕ) (x : level p M (n+1)) :
    step p n (transport p e (n+1) x) = transport p e n (step p n x) :=
  Subtype.ext (map_nsmul e p x.val).symm

abbrev compatible (M : Type*) [AddCommGroup M] :=
  {x : ∀ n : ℕ, level p M n // ∀ n, step p n (x (n+1)) = x n}

def transfer (e : M ≃+ N) (x : compatible p M) : compatible p N :=
  ⟨fun n => transport p e n (x.val n), fun n =>
    (step_transport p e n (x.val (n+1))).trans (congrArg (transport p e n) (x.property n))⟩

variable (R : Type*) [CommRing R] [Module R M] [Module R N]

def identify : compatible p M ≃ tower R p M where
  toFun x := ⟨fun n => (x.val n).val, by simpa using (x.val 0).property,
    fun n => congrArg Subtype.val (x.property n)⟩
  invFun y := ⟨fun n => ⟨y.val n, by
    induction n with
    | zero => simpa using y.property.1
    | succ n ih => rw [pow_succ, mul_smul, y.property.2 n]; exact ih⟩,
    fun n => Subtype.ext (y.property.2 n)⟩
  left_inv x := Subtype.ext (funext fun _ => Subtype.ext rfl)
  right_inv y := Subtype.ext rfl

theorem transfer_identify (e : M ≃+ N) (x : compatible p M) :
    identify p R (transfer p e x) = onTower R p e.toAddMonoidHom (identify p R x) := rfl

end Q473Plus.Cad.Fiber7
