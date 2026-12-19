import Q473Plus.Effect.RegularEigen
import Q473Plus.Lie.EigenTrace

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport Q473Plus.Lie.Primes
variable {k n : ℕ} {R : Type} [Ring R]

def catalogDisc (rankCap n : ℕ) (catalog : (s : ℕ) → Finset (ProductTable s)) : ℕ :=
  (Finset.range (rankCap+1)).sup fun s => (catalog s).sup fun c =>
    (gramChoices s (n * tableBound c ^ 2)).sup fun G => (Matrix.of G).det.natAbs

theorem table_disc_le (D : Coordinates (1 : R) k) (f : R →+* Matrix (Fin n) (Fin n) ℤ)
    {rankCap : ℕ} {catalog : (s : ℕ) → Finset (ProductTable s)}
    (hk : k ≤ rankCap) (hc : regularCoefficients D ∈ catalog k) :
    (Matrix.of fun i j => (f (basisElement D i) * f (basisElement D j)).trace).det.natAbs ≤
      catalogDisc rankCap n catalog := by
  let G := fun i j => (f (basisElement D i) * f (basisElement D j)).trace
  have bound (i j : Fin k) : |G i j| ≤ ((n * tableBound (regularCoefficients D) ^ 2 : ℕ) : ℤ) := by
    have h : (G i j).natAbs ≤ n * tableBound (regularCoefficients D) ^ 2 := by
      apply trace_natAbs_le_of_eigen
      intro z v hv he
      apply table_eigen D ((Int.castRingHom ℂ).mapMatrix.comp f) i j z v hv
      rwa [RingHom.comp_apply,map_mul f]
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr h
  have mem : G ∈ gramChoices k (n * tableBound (regularCoefficients D) ^ 2) :=
    Finset.mem_Icc.mpr ⟨fun i j => (abs_le.mp (bound i j)).1,
      fun i j => (abs_le.mp (bound i j)).2⟩
  unfold catalogDisc
  exact Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    (Finset.le_sup_of_le hc (Finset.le_sup_of_le mem le_rfl))

def pullCoordinates {S : Type} [Ring S] (e : S ≃+* R) (D : Coordinates (1 : R) k) :
    Coordinates (1 : S) k where
  encode := D.encode.comp e.toAddMonoidHom
  decode := e.symm.toAddMonoidHom.comp D.decode
  roundtrip := by intro v; simp [D.roundtrip]
  project := by intro a; simp [D.project]
  action := fun b => D.action (e b)
  right := by intro v b; simp [D.right]

theorem pull_table {S : Type} [Ring S] (e : S ≃+* R) (D : Coordinates (1 : R) k) :
    regularCoefficients (pullCoordinates e D) = regularCoefficients D := by
  funext i j t
  simp [regularCoefficients,basisElement,pullCoordinates]

end Q473Plus.Effect.RankTables
