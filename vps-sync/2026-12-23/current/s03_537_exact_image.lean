import s03_537_trace_min

namespace Q473.TraceMin537

variable {n p : ℕ} [Fact p.Prime]

abbrev Vec537 (n p : ℕ) [Fact p.Prime] := Fin n → ℤ_[p]

def lattice537 (n p a s : ℕ) [Fact p.Prime] :
    Submodule ℤ_[p] (Vec537 n p × Vec537 n p) where
  carrier := {z | (∀ i, (p : ℤ_[p]) ^ m a s i ∣ z.1 i) ∧
                   (∀ i, (p : ℤ_[p]) ^ mDual a s i ∣ z.2 i)}
  zero_mem' := ⟨fun _ => dvd_zero _, fun _ => dvd_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,hy⟩ ⟨hx',hy'⟩
    exact ⟨fun i => dvd_add (hx i) (hx' i), fun i => dvd_add (hy i) (hy' i)⟩
  smul_mem' := by
    rintro c x ⟨hx,hy⟩
    exact ⟨fun i => dvd_mul_of_dvd_right (hx i) c, fun i => dvd_mul_of_dvd_right (hy i) c⟩

def images537 (n p t : ℕ) [Fact p.Prime] : Set (Vec537 n p × Vec537 n p) :=
  {z | ∃ X : Matrix (Fin n) (Fin n) ℤ_[p], depth t X ∧ X.trace = 0 ∧
    ∃ v w : Vec537 n p, (X.mulVec v, (-X.transpose).mulVec w) = z}

private theorem bounds537 {a s d : ℕ} {i j : Fin n}
    (h : a*n+s+i.val ≤ n*d+j.val) : m a s i ≤ d ∧ mDual a s j ≤ d := by
  rw [Nat.mul_comm a n] at h
  have ha : a ≤ d := by
    by_contra! bad
    have b := Nat.mul_le_mul_left n (show d + 1 ≤ a by omega)
    rw [Nat.mul_add, Nat.mul_one] at b
    omega
  by_cases e : a = d
  · subst d
    unfold m mDual
    split_ifs <;> omega
  · unfold m mDual
    split_ifs <;> omega

theorem exact_image537 (hn : 3 ≤ n) (a s : ℕ) (hs : 0 < s) (hsn : s < n) :
    Submodule.span ℤ_[p] (images537 n p (a*n+s)) = lattice537 n p a s := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨X,hX,_,v,w,rfl⟩
    constructor
    · intro i
      change (p : ℤ_[p]) ^ m a s i ∣ ∑ j, X i j * v j
      apply Finset.dvd_sum
      intro j _
      obtain ⟨d,hd,hdiv⟩ := hX i j
      exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (bounds537 hd).1).trans hdiv) _
    · intro j
      change (p : ℤ_[p]) ^ mDual a s j ∣ ∑ i, -(X i j) * w i
      apply Finset.dvd_sum
      intro i _
      obtain ⟨d,hd,hdiv⟩ := hX i j
      apply dvd_mul_of_dvd_left
      exact dvd_neg.mpr ((pow_dvd_pow _ (bounds537 hd).2).trans hdiv)
  · rintro ⟨v,w⟩ ⟨hv,hw⟩
    let M := Submodule.span ℤ_[p] (images537 n p (a*n+s))
    have eq : (v,w) = ∑ i : Fin n, (Pi.single i (v i), Pi.single i (w i)) := by
      apply Prod.ext <;> funext j <;>
        simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [eq]
    apply M.sum_mem
    intro i _
    obtain ⟨⟨X,hX,tX,x⟩,⟨Y,hY,tY,y⟩⟩ := witnesses (p := p) hn a s hs hsn i
    have left : (Pi.single i ((p : ℤ_[p]) ^ m a s i), (0 : Vec537 n p)) ∈ M := by
      apply Submodule.subset_span
      refine ⟨X,hX,tX,Pi.single (⟨n-1, by omega⟩ : Fin n) 1,0,?_⟩
      rw [x, Matrix.mulVec_zero]
    have right : ((0 : Vec537 n p), Pi.single i ((p : ℤ_[p]) ^ mDual a s i)) ∈ M := by
      apply Submodule.subset_span
      refine ⟨Y,hY,tY,0,Pi.single (⟨0, by omega⟩ : Fin n) 1,?_⟩
      rw [y, Matrix.mulVec_zero]
    obtain ⟨c,hc⟩ := hv i
    obtain ⟨b,hb⟩ := hw i
    change v i = (p : ℤ_[p]) ^ m a s i * c at hc
    change w i = (p : ℤ_[p]) ^ mDual a s i * b at hb
    have h := M.add_mem (M.smul_mem c left) (M.smul_mem b right)
    have ecomp : ((Pi.single i (v i), Pi.single i (w i)) : Vec537 n p × Vec537 n p) =
        c • ((Pi.single i ((p : ℤ_[p]) ^ m a s i), 0) : Vec537 n p × Vec537 n p) +
        b • ((0, Pi.single i ((p : ℤ_[p]) ^ mDual a s i)) : Vec537 n p × Vec537 n p) := by
      apply Prod.ext <;> funext j <;> by_cases e : j = i <;>
        simp [Pi.single_apply, e, hc, hb, mul_comm]
    rw [ecomp]
    exact h

end Q473.TraceMin537
