import FiniteFrame53

namespace Q473Plus.Cad

/-- The graph of an equivariant frame has constant diagonal quotient. -/
theorem tate6_diagonal_choice
    {M G L Y : Type*} [Group G] [MulAction G M]
    (trans : ∀ m n : M, ∃ g : G, g • m = n)
    (q : M → (G → L) → Y)
    (diag : ∀ (g : G) (n : M) (w : G → L), q (g • n) (fun i => w (i * g)) = q n w)
    (v : M → G → L)
    (shift : ∀ (g : G) (n : M) (i : G), v (g • n) i = v n (i * g))
    (m n : M) : q m (v m) = q n (v n) := by
  obtain ⟨g, rfl⟩ := trans m n
  exact (diag g m (v m)).symm.trans
    (congrArg (q (g • m)) (funext fun i => (shift g m i).symm))

/-- For a fixed frame witness, the descended point is uniquely determined
even if its representative is specified at just one marking. -/
theorem tate6_fixed_choice
    {M G L Y Γ : Type*} [Group Γ] [MulAction Γ Y]
    (q : M → (G → L) → Y) (v : M → G → L)
    (y : {z : Y // ∀ σ : Γ, σ • z = z})
    (point : ∀ n : M, q n (v n) = y.val) (m : M) :
    ∃! z : {z : Y // ∀ σ : Γ, σ • z = z}, ∃ n : M, q n (v n) = z.val := by
  refine ⟨y, ⟨m, point m⟩, ?_⟩
  rintro z ⟨n, hn⟩
  exact Subtype.ext (hn.symm.trans (point n))

end Q473Plus.Cad
