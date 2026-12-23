import Mathlib

namespace Q473.CE74.Depth772
open scoped Topology
open PadicInt

theorem uniform_depth (p : ℕ) [Fact p.Prime]
    {U : Type*} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    (A : U → Matrix (Fin 4) (Fin 4) (PadicInt p))
    (hA : Topology.IsInducing A) (h1 : A 1 = 1)
    (V : Set U) (hv : V ∈ 𝓝 (1 : U)) :
    ∃ n : ℕ, ∀ x : U, (∀ i j : Fin 4,
      PadicInt.toZModPow n (A x i j) =
      PadicInt.toZModPow n ((1 : Matrix (Fin 4) (Fin 4) (PadicInt p)) i j)) → x ∈ V := by
  let B : U → Fin 4 → Fin 4 → PadicInt p := fun x i j => A x i j
  have hb : Topology.IsInducing B := hA
  rw [hb.nhds_eq_comap] at hv
  obtain ⟨W,hw,hsub⟩ := Filter.mem_comap.mp hv
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hw
  obtain ⟨n,hn⟩ := PadicInt.exists_pow_neg_lt p hε
  refine ⟨n,fun x hx => hsub (show B x ∈ W from hball ?_)⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  rw [dist_pi_lt_iff hε]
  intro j
  change dist (A x i j) (A 1 i j) < ε
  rw [h1]
  apply lt_of_le_of_lt _ hn
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, hx i j, sub_self]

end Q473.CE74.Depth772
#print axioms Q473.CE74.Depth772.uniform_depth
