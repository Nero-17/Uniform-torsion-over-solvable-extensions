import Q473Plus.LowImages
namespace Q473Plus
open Matrix
noncomputable section
variable {p g : ℕ} [Fact p.Prime] {N M R : Type}

def blockLeft (x : N ⊕ M → R) : N → R := fun i => x (.inl i)
def blockRight (x : N ⊕ M → R) : M → R := fun i => x (.inr i)

abbrev fourLayerSpace (p n g : ℕ) :=
  let V := Fin (2*g) → ZMod (p^n)
  (V × V) × ((V × V) × ((V × V) × (V × V)))

def fourLayerBlocks (p n g : ℕ) :
    (FourPairs (Fin (2*g)) → ZMod (p^n)) ≃+ fourLayerSpace p n g where
  toFun x := (((blockLeft x), (blockLeft (blockRight x))), (((blockLeft (blockLeft (blockRight (blockRight x)))), (blockRight (blockLeft (blockRight (blockRight x))))), (((blockLeft (blockLeft (blockRight (blockRight (blockRight x))))), (blockRight (blockLeft (blockRight (blockRight (blockRight x)))))), ((blockLeft (blockRight (blockRight (blockRight (blockRight x))))), (blockRight (blockRight (blockRight (blockRight (blockRight x)))))))))
  invFun y := (Sum.elim y.1.1 (Sum.elim y.1.2 (Sum.elim (Sum.elim y.2.1.1 y.2.1.2) (Sum.elim (Sum.elim y.2.2.1.1 y.2.2.1.2) (Sum.elim y.2.2.2.1 y.2.2.2.2)))))
  left_inv x := by
    funext j
    rcases j with i | i | (i | i) | (i | i) | (i | i) <;> rfl
  right_inv y := rfl
  map_add' _ _ := rfl

variable [Fintype N] [Fintype M] [DecidableEq N] [DecidableEq M]
theorem blockLeft_action (a : Matrix.GeneralLinearGroup N ℤ_[p])
    (b : Matrix.GeneralLinearGroup M ℤ_[p]) (n : ℕ) (x : N ⊕ M → ZMod (p^n)) :
    blockLeft (((addBlock a b).val.map (PadicInt.toZModPow n)).mulVec x) =
      (a.val.map (PadicInt.toZModPow n)).mulVec (blockLeft x) := by
  funext i
  simp [blockLeft, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, addBlock]

theorem blockRight_action (a : Matrix.GeneralLinearGroup N ℤ_[p])
    (b : Matrix.GeneralLinearGroup M ℤ_[p]) (n : ℕ) (x : N ⊕ M → ZMod (p^n)) :
    blockRight (((addBlock a b).val.map (PadicInt.toZModPow n)).mulVec x) =
      (b.val.map (PadicInt.toZModPow n)).mulVec (blockRight x) := by
  funext i
  simp [blockRight, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, addBlock]

def fourLayerAction (a b : Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) (n : ℕ) :
    fourLayerSpace p n g → fourLayerSpace p n g :=
  let pair := Prod.map (a.val.map (PadicInt.toZModPow n)).mulVec
    (b.val.map (PadicInt.toZModPow n)).mulVec
  Prod.map pair (Prod.map pair (Prod.map pair pair))

set_option maxHeartbeats 1600000 in
theorem fourLayerBlocks_action {G : Type} [Group G]
    (ρ dual : G →* Matrix.GeneralLinearGroup (Fin (2*g)) ℤ_[p]) (s : G) (n : ℕ)
    (x : FourPairs (Fin (2*g)) → ZMod (p^n)) :
    fourLayerBlocks p n g (((fourPairRep ρ dual s).val.map (PadicInt.toZModPow n)).mulVec x) =
      fourLayerAction (ρ s) (dual s) n (fourLayerBlocks p n g x) := by
  have blk {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
      (a : G →* Matrix.GeneralLinearGroup I ℤ_[p])
      (b : G →* Matrix.GeneralLinearGroup J ℤ_[p]) :
      blockRep a b s = addBlock (a s) (b s) := rfl
  have app (v : FourPairs (Fin (2*g)) → ZMod (p^n)) : fourLayerBlocks p n g v = (((blockLeft v), (blockLeft (blockRight v))), (((blockLeft (blockLeft (blockRight (blockRight v)))), (blockRight (blockLeft (blockRight (blockRight v))))), (((blockLeft (blockLeft (blockRight (blockRight (blockRight v))))), (blockRight (blockLeft (blockRight (blockRight (blockRight v)))))), ((blockLeft (blockRight (blockRight (blockRight (blockRight v))))), (blockRight (blockRight (blockRight (blockRight (blockRight v))))))))) := rfl
  simp only [app, fourPairRep, blk, blockLeft_action,
    blockRight_action, fourLayerAction, Prod.map]
end
end Q473Plus

