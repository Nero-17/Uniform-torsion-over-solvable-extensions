import Q473Plus.Lie.ApproxRank
namespace Q473Plus.Lie.Nearby
open Matrix
variable {I J V F : Type} [Fintype I] [DecidableEq I] [CommRing V] [IsDomain V]
  [ValuationRing V] [Field F] [Algebra V F] [IsFractionRing V F]

theorem approx_rank_span (p δ : V) (a b n : ℕ) (hp : p ≠ 0) (hnp : ¬ IsUnit p)
    (hn : a+b < n) (hδ : δ^2 ∣ p^a)
    (P Q : Matrix I I F) (inv : Q * P = 1)
    (hint : ∀ i j, IsLocalization.IsInteger V (P i j))
    (hden : ∀ i j, IsLocalization.IsInteger V (algebraMap V F δ * Q i j))
    (Y : J → Matrix I I F) (rep : CommonRepeated (fun j => P * Y j * Q))
    (X : Matrix I I V) (mem : X.map (algebraMap V F) ∈ Submodule.span F (Set.range Y))
    (entry : ∃ i j, IsUnit (X i j))
    (w u : I → V) (approx : ∀ i j, p^(n-b) ∣ X i j - w i * u j) : False := by
  apply approx_rank p δ a b n hp hnp hn hδ P Q inv hint hden X _ entry w u approx
  generalize X.map (algebraMap V F) = Z at mem ⊢
  intro i j
  rcases rep i j with hz | ⟨k,l,hr⟩
  · left
    induction mem using Submodule.span_induction with
    | mem z hz' => obtain ⟨t,rfl⟩ := hz'; exact hz t
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add,add_mul,hx,hy]
    | smul t x _ hx => simp [hx]
  · right
    refine ⟨k,l,?_⟩
    induction mem using Submodule.span_induction with
    | mem z hz' => obtain ⟨t,rfl⟩ := hz'; exact hr t
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add,add_mul,hx.1,hx.2.1,hx.2.2,hy.1,hy.2.1,hy.2.2]
    | smul t x _ hx => simp [hx.1,hx.2.1,hx.2.2]
end Q473Plus.Lie.Nearby
