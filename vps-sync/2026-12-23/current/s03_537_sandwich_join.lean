import s03_537_exact_image
import s03_537_conditional
import Q473Plus.Surface.WeightedErrorImage
import Q473Plus.Exact.RealizationIntegral

namespace Q473.Join537
open TraceMin537 Images537 Q473Plus.Surface Q473Plus.Exact.Words
open scoped Matrix
noncomputable section

variable {n p : ℕ} [Fact p.Prime]

abbrev V (n p : ℕ) [Fact p.Prime] := Vec537 n p × Vec537 n p
abbrev I (n : ℕ) := Fin n ⊕ Fin n

def wt : I n → ℤ
  | .inl i => (i.val : ℤ) + 1
  | .inr i => -((i.val : ℤ) + 1)

def err (X : Matrix (I n) (I n) ℤ_[p]) (v : V n p) : V n p :=
  let z := X *ᵥ Sum.elim v.1 v.2
  (fun i => z (.inl i), fun i => z (.inr i))

def second (v w : V n p) : Submodule ℤ_[p] (V n p) :=
  Submodule.span ℤ_[p] {v,w} ⊔
    LinearMap.range ((p : ℤ_[p]) • (LinearMap.id : Module.End ℤ_[p] (V n p)))

def lie (t : ℕ) (L : Submodule ℤ_[p] (V n p)) : Submodule ℤ_[p] (V n p) :=
  Submodule.span ℤ_[p] {z | ∃ X : Matrix (Fin n) (Fin n) ℤ_[p],
    depth t X ∧ X.trace = 0 ∧ ∃ x ∈ L, (X.mulVec x.1, (-X.transpose).mulVec x.2) = z}

private theorem sumDepth (a s : ℕ) (hs : s < n) :
    (∑ i : Fin n, m a s i) + (∑ i : Fin n, mDual a s i) = 2 * (a*n+s) := by
  have hn : 0 < n := by omega
  have hd : (a*n+s)/n = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hs, zero_add]
  have hr : (a*n+s)%n = s := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have H := total_depth n (a*n+s) hn
  rw [hd, hr] at H
  have r : (fun i : Fin n => m a s i) = fun i => rowDepth a n s i.val := by
    funext i
    unfold m rowDepth
    split_ifs <;> omega
  have c : (fun i : Fin n => mDual a s i) = fun i => colDepth a s i.val := by
    funext i
    unfold mDual colDepth
    split_ifs <;> omega
  rw [r, c, Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  exact H

theorem sandwich_join (hn : 3 ≤ n) (a s : ℕ) (hs : 0 < s) (hsn : s < n)
    (v w : V n p) (B U : Set (Module.End ℤ_[p] (V n p)))
    (lo : B ⊆ U)
    (hi : ∀ u ∈ U, ∃ b ∈ B, ∃ X ∈ weightedError p n (wt (n := n)) (a*n+s+8*n),
      ∀ x : V n p, u x = b (x + err X x))
    (std : diffs B ⊤ = Submodule.span ℤ_[p] (images537 n p (a*n+s)))
    (alt : diffs B (second v w) = lie (a*n+s) (second v w)) :
    diffs U ⊤ = lattice537 n p a s ∧
    (∑ i : Fin n, m a s i) + (∑ i : Fin n, mDual a s i) = 2 * (a*n+s) ∧
    (∀ x ∈ lattice537 n p a s, (p : ℤ_[p]) • x ∈ diffs U (second v w)) ∧
    (∀ X ∈ weightedError p n (wt (n := n)) (a*n+s+8*n), ∀ x : V n p,
      ∃ y ∈ lattice537 n p a s, err X x = (p : ℤ_[p]) • y) ∧
    diffs U ⊤ = diffs B ⊤ ∧ diffs U (second v w) = diffs B (second v w) ∧
    diffs U (second v w) = lie (a*n+s) (second v w) := by
  have eq := std.trans (exact_image537 hn a s hs hsn)
  have large (x : V n p) : (p : ℤ_[p]) • x ∈ second v w :=
    Submodule.mem_sup_right (show (p : ℤ_[p]) • x ∈ LinearMap.range
      ((p : ℤ_[p]) • (LinearMap.id : Module.End ℤ_[p] (V n p))) from ⟨x,rfl⟩)
  have minimum (x : V n p) : (p : ℤ_[p])^(a+1) • x ∈ diffs B ⊤ := by
    rw [eq]
    constructor
    · intro i
      change (p : ℤ_[p]) ^ m a s i ∣ (p : ℤ_[p])^(a+1) * x.1 i
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (show m a s i ≤ a+1 by unfold m; split <;> omega)) _
    · intro i
      change (p : ℤ_[p]) ^ mDual a s i ∣ (p : ℤ_[p])^(a+1) * x.2 i
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (show mDual a s i ≤ a+1 by unfold mDual; split <;> omega)) _
  have deep (X : Matrix (I n) (I n) ℤ_[p]) (hX : X ∈ weightedError p n (wt (n := n)) (a*n+s+8*n))
      (x : V n p) : ∃ y : V n p, err X x = (p : ℤ_[p])^(a+2) • y := by
    have hw (i : I n) : -(n : ℤ) ≤ wt i ∧ wt i ≤ n := by
      cases i <;> simp only [wt] <;> omega
    obtain ⟨z,hz⟩ := weightedError_eight (by omega : 0 < n) hw
      (Nat.le_add_right (a*n) s) hX (Sum.elim x.1 x.2)
    refine ⟨(fun i => z (.inl i), fun i => z (.inr i)), ?_⟩
    unfold err
    rw [hz]
    rfl
  have same (M : Submodule ℤ_[p] (V n p)) (h : ∀ x, (p : ℤ_[p]) • x ∈ M) :
      diffs U M = diffs B M := by
    refine (unchanged (R := ℤ_[p]) (fun x : V n p => x) (by simp)
      (p : ℤ_[p]) a (fun _ => a+1) (fun _ => le_rfl) B U lo minimum M h ?_).2
    intro u hu x _
    obtain ⟨b,hb,X,hX,hbX⟩ := hi u hu
    obtain ⟨y,hy⟩ := deep X hX x
    exact ⟨b,hb,y, by rw [hbX x, hy]⟩
  have topEq := same ⊤ (fun _ => trivial)
  have secEq := same _ large
  refine ⟨topEq.trans eq, sumDepth a s hsn, ?_, ?_, topEq, secEq, secEq.trans alt⟩
  · intro x hx
    rw [secEq]
    rw [← eq] at hx
    have h : diffs B ⊤ ≤ (diffs B (second v w)).comap
        ((p : ℤ_[p]) • (LinearMap.id : Module.End ℤ_[p] (V n p))) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨b,hb,z,_,rfl⟩
      change (p : ℤ_[p]) • (b z - z) ∈ diffs B (second v w)
      exact Submodule.subset_span ⟨b,hb,_,large z,by rw [map_smul, smul_sub]⟩
    exact h hx
  · intro X hX x
    obtain ⟨y,hy⟩ := deep X hX x
    refine ⟨(p : ℤ_[p])^(a+1) • y, by rw [← eq]; exact minimum y, ?_⟩
    rw [hy, pow_succ' (p : ℤ_[p]) (a+1), mul_smul]

#print axioms sandwich_join
end
end Q473.Join537
