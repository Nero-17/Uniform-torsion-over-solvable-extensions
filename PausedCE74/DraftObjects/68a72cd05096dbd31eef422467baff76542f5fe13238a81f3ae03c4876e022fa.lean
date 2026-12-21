import RankChange
import Q473Plus.Lie.FrameDenom
import Q473Plus.Lie.OrderAction
import Q473Plus.Lie.NearbyForbid
namespace Q473Plus.Lie.Nearby
open Matrix Grid.Model
variable {p d a : ℕ} [Fact p.Prime] {L : Type} [Field L] [Algebra ℚ_[p] L]
    {V F I : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [Field F] [Algebra V F] [IsFractionRing V F] [Fintype I] [DecidableEq I]

theorem rank_gram_actual (O : LocalIntegers p L) (S : Set (Mat d p)) (φ : O.V →+* V)
    (hp : (p : V) ≠ 0) (nonunit : ¬ IsUnit (p : V))
    (T G M : Matrix I I V) (gram : G = Tᵀ * M * T) (hd : G.det ∣ (p : V)^a)
    (x y : I → Matrix (Fin d) (Fin d) F)
    (hx : ∀ j, x j = ∑ i, T i j • y i)
    (hint : ∀ i k j, IsLocalization.IsInteger V (x i k j))
    (one : (1 : Matrix (Fin d) (Fin d) F) ∈ Submodule.span V (Set.range y))
    (P Q : Matrix (Fin d) (Fin d) F) (inv : Q * P = 1)
    (basis : columnLattice V y = Submodule.span V (Set.range (fun j => fun i => Q i j)))
    (rep : CommonRepeated (fun X : S =>
      P * (X.val.map (φ.comp (algebraMap ℤ_[p] O.V))).map (algebraMap V F) * Q))
    {r : ℕ} [NeZero r] (total : ∀ q z : V, q ∣ z ∨ z ∣ q)
    (β : Fin r → V) (b n : ℕ) (hn : a + b < n)
    (w : Fin d → V) (i : Fin d) (hi : IsUnit (w i))
    (f : Fin r → Fin r → Mat d p) (hf : ∀ k l, f k l ∈ S)
    (upper : ∀ z, along (φ.comp (algebraMap ℤ_[p] O.V)) β ((p : V)^n) w (act f z))
    (lower : ∃ z, (p : V)^n ∣ flat (φ.comp (algebraMap ℤ_[p] O.V)) β (act f z) i -
      (p : V)^b * w i) : False := by
  have den := frame_denominator T.det Q (columnLattice V y)
    (fun _ hw => column_integral T x y hx hint hw)
    (fun j => by rw [basis]; exact Submodule.subset_span (Set.mem_range_self j))
  have intP := frame_integral P Q (mul_eq_one_comm.mp inv) (columnLattice V y)
    (column_mem y one) basis.le
  exact rank_change_actual total (φ.comp (algebraMap ℤ_[p] O.V)) β S (p : V)
    T.det hp nonunit a b n hn (gram_index T M G _ _ gram hd).1 P Q intP den inv rep
    w i hi f hf upper lower
end Q473Plus.Lie.Nearby
