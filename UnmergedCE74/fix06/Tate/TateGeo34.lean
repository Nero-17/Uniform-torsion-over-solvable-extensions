import ITatePrimary

namespace Q473.ITateProd

private theorem raiseExponent34 {X : Type*} [AddCommGroup X]
    {p n b : ℕ} {x : X} (h : p ^ n • x = 0) (le : n ≤ b) :
    p ^ b • x = 0 := by
  rw [← Nat.sub_add_cancel le, pow_add, mul_smul, h, smul_zero]

variable (p : ℕ) (ι M N : Type*) [Finite ι] [AddCommGroup M] [AddCommGroup N]

theorem primaryPairsBound34 (x : ι → ↥(primary p M) × ↥(primary p N)) :
    ∃ b : ℕ, ∀ i : ι, p ^ b • (x i).1.val = 0 ∧ p ^ b • (x i).2.val = 0 := by
  classical
  letI := Fintype.ofFinite ι
  have hx (i : ι) : ∃ n : ℕ, p ^ n • (x i).1.val = 0 := (x i).1.property
  have hy (i : ι) : ∃ n : ℕ, p ^ n • (x i).2.val = 0 := (x i).2.property
  choose a ha using hx
  choose b hb using hy
  refine ⟨Finset.univ.sup (fun i => max (a i) (b i)), ?_⟩
  intro i
  have le : max (a i) (b i) ≤ Finset.univ.sup (fun j => max (a j) (b j)) :=
    Finset.le_sup (f := fun j => max (a j) (b j)) (Finset.mem_univ i)
  exact ⟨raiseExponent34 (ha i) ((le_max_left _ _).trans le),
    raiseExponent34 (hb i) ((le_max_right _ _).trans le)⟩

def primaryPairs34 :
    ↥(primary p (ι → M × N)) ≃+ (ι → ↥(primary p M) × ↥(primary p N)) where
  toFun x i :=
    (⟨(x.val i).1, by
      obtain ⟨n, hn⟩ := x.property
      exact ⟨n, congrArg (fun y : ι → M × N => (y i).1) hn⟩⟩,
     ⟨(x.val i).2, by
      obtain ⟨n, hn⟩ := x.property
      exact ⟨n, congrArg (fun y : ι → M × N => (y i).2) hn⟩⟩)
  invFun x := ⟨fun i => ((x i).1.val, (x i).2.val), by
    obtain ⟨b, hb⟩ := primaryPairsBound34 p ι M N x
    refine ⟨b, ?_⟩
    funext i
    exact Prod.ext (hb i).1 (hb i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem primaryPairs34_apply (x : primary p (ι → M × N)) (i : ι) :
    ((primaryPairs34 p ι M N x i).1.val, (primaryPairs34 p ι M N x i).2.val) =
      x.val i := rfl

theorem primaryPairs34_symm_apply (x : ι → ↥(primary p M) × ↥(primary p N)) (i : ι) :
    ((primaryPairs34 p ι M N).symm x).val i = ((x i).1.val, (x i).2.val) := rfl

end Q473.ITateProd
