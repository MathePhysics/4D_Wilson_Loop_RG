/-
`prop:sf-vector` of BALABAN_CORE.tex, the hypothesis (H2) of `prop:sf-bounds` for the operator `G` on `1`-forms in
the fine model (`a₀ = 1`), at `𝐔 = e^{iX}` with links in `G^c`: for `u = G(J + D^*_𝐔K)`, i.e. `πu = u` and
`π T(𝐔)u = π(J + D^*_𝐔K)` (`decay_U_comp`), at every site
`Δ_𝐔u = πJ + D^*_𝐔(πK) + 𝒵u + 𝒩u + 𝓕u` with `𝒵` of `SFVectorZ`, `𝒩u = -πQ_op u`, and `𝓕u = πD_𝐔P(𝐔)D^*_𝐔u`
(`eq:sf-vector-operator`).

* `Lap_comm_pi`: `Δ_𝐔π = πΔ_𝐔` for links in `G^c`;
* `Zop_apply'`: `𝒵u = -π(Δ(𝐔)u + D_𝐔D^*_𝐔u - Δ_𝐔u)`;
* `localEqn_G`: the structure `LocalEqn` for `u`, `f = πJ`, `g_kν = πK_νk`.
-/
module

public import CoreLean.SFVectorZ

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  SequenceOperators CompressedInverse SFLocal LocalLaplacian

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "NF" => SequenceAverages.N0 S

/-- `Δ_𝐔π = πΔ_𝐔` for links in `G^c`. -/
lemma Lap_comm_pi [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N NF)
    (hU : ∀ μ x, U μ x ∈ G.complexified) (f : Site NF → Mat) (x : Site NF) :
    Lap 1 U (piF0 hG Set.univ f) x = piProj hG (Lap 1 U f x) := by
  have h1 : ∀ ν, Dfw 1 U ν (piF0 hG Set.univ f) = piF0 hG Set.univ (Dfw 1 U ν f) := fun ν => funext fun z => by
    rw [Dfw_comm_pi S hG U hU ν f z]; simp [piF0, Set.indicator_apply]
  show ∑ ν, Dbw 1 U ν (Dfw 1 U ν (piF0 hG Set.univ f)) x = piProj hG (∑ ν, Dbw 1 U ν (Dfw 1 U ν f) x)
  rw [proj_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [h1, Dbw_comm_pi S hG U hU]

lemma piF0_univ_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (f : Site NF → Mat) :
    piF0 hG Set.univ f = fun z => piProj hG (f z) := by
  funext z; simp [piF0, Set.indicator_apply]

/-- `𝒵u = -π(Δ(𝐔)u + D_𝐔D^*_𝐔u - Δ_𝐔u)`. -/
lemma Zop_apply' {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) (X : Fin 4 → Site NF → Mat)
    (u : Fin 4 → Site NF → Mat) (μ : Fin 4) (z : Site NF) :
    Zop S hG X u μ z = -piProj hG (hessLin a1 hG (by simp [a1]) (cfgX X) u μ z +
      D0L a1 (cfgX X) (Ds1L a1 (cfgX X) u) μ z - Lap a1 (cfgX X) (u μ) z) := by
  simp only [Zop, LinearMap.neg_apply, LinearMap.comp_apply, Pi.neg_apply]
  rw [piF1_univ_apply]
  rfl

/-- **(H2) for `G`** (`eq:sf-vector-operator`): `Δ_𝐔u = πJ + D^*_𝐔(πK) + 𝒵u + 𝒩u + 𝓕u` at every site, for
`πu = u` and `πT(𝐔)u = π(J + D^*_𝐔K)`. -/
theorem localEqn_G [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Mat)
    (W : Site NF → Site NF → (Matrix (Fin N) (Fin N) ℂ)ˣ) (QOp : Module.End ℂ (Fin 4 → Site NF → Mat))
    (hUc : ∀ μ x, cfgX X μ x ∈ G.complexified) (J : Fin 4 → Site NF → Mat) (K : Fin 4 → Fin 4 → Site NF → Mat)
    (v : Fin 4 → Site NF → Mat) (hv : piF1 hG Set.univ v = v)
    (hT : piF1 hG Set.univ (TU S hG X W QOp v) = piF1 hG Set.univ (J + DsU S X K)) :
    LocalEqn S X Set.univ v (fun k x => piProj hG (J k x)) (fun k ν x => piProj hG (K ν k x)) (Zop S hG X v)
      (fun k x => -piProj hG (QOp v k x))
      (fun k x => piProj hG (Dfw 1 (cfgX X) k (Pop S X W Set.univ (Ds1L a1 (cfgX X) v)) x)) (Zc S hG X) := by
  refine ⟨fun x _ k => ?_, fun z => Zop_rep S hG X v z⟩
  have hneg : ∀ Z : Mat, piProj hG (-Z) = -piProj hG Z := fun Z => by simpa using proj_smul hG (-1) Z
  have hsub : ∀ Y Z : Mat, piProj hG (Y - Z) = piProj hG Y - piProj hG Z := fun Y Z => by
    rw [sub_eq_add_neg, proj_add, hneg, ← sub_eq_add_neg]
  -- `u = πu` pointwise, and `Δ_𝐔u_k = πΔ_𝐔u_k`
  have hvk : v k = piF0 hG Set.univ (v k) := by
    rw [piF0_univ_eq]; funext z
    have := congrFun (congrFun hv k) z
    rw [piF1_univ_apply] at this
    exact this.symm
  have hL : Lap 1 (cfgX X) (v k) x = piProj hG (Lap 1 (cfgX X) (v k) x) := by
    conv_lhs => rw [hvk]
    exact Lap_comm_pi S hG (cfgX X) hUc (v k) x
  have hT' := congrFun (congrFun hT k) x
  rw [piF1_univ_apply, piF1_univ_apply] at hT'
  -- the pieces of `T(𝐔)u`
  have hTU : TU S hG X W QOp v k x = hessLin a1 hG (by simp [a1]) (cfgX X) v k x +
      D0L a1 (cfgX X) (Ds1L a1 (cfgX X) v) k x -
        D0L a1 (cfgX X) (Pop S X W Set.univ (Ds1L a1 (cfgX X) v)) k x + QOp v k x := by
    simp only [TU, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply, map_sub,
      Pi.add_apply, Pi.sub_apply]
    abel
  have hZ := Zop_apply' S hG X v k x
  have hDs : piProj hG (DsU S X K k x) = Ds1 1 (cfgX X) (fun ν x => piProj hG (K ν k x)) x := by
    simp only [DsU, Ds1]
    rw [proj_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← Dbw_comm_pi S hG (cfgX X) hUc, piF0_univ_eq]
  have hD0 : D0L a1 (cfgX X) (Pop S X W Set.univ (Ds1L a1 (cfgX X) v)) k x =
      Dfw 1 (cfgX X) k (Pop S X W Set.univ (Ds1L a1 (cfgX X) v)) x := by
    simp [D0L_apply, D0, a1]
  have hLa : Lap a1 (cfgX X) (v k) x = Lap 1 (cfgX X) (v k) x := by simp [a1]
  rw [hTU] at hT'
  rw [hLa] at hZ
  rw [hL, ← hDs, ← hD0]
  set A := hessLin a1 hG (by simp [a1]) (cfgX X) v k x
  set B := D0L a1 (cfgX X) (Ds1L a1 (cfgX X) v) k x
  set Pp := D0L a1 (cfgX X) (Pop S X W Set.univ (Ds1L a1 (cfgX X) v)) k x
  set Lp := Lap 1 (cfgX X) (v k) x
  have hT2 : piProj hG (A + B - Pp) + piProj hG (QOp v k x) = piProj hG (J k x) + piProj hG (DsU S X K k x) := by
    rw [← proj_add, ← proj_add]; exact hT'
  rw [hsub, proj_add] at hT2
  rw [hsub, proj_add] at hZ
  rw [hZ, show piProj hG (J k x) = piProj hG A + piProj hG B - piProj hG Pp + piProj hG (QOp v k x) -
    piProj hG (DsU S X K k x) by rw [hT2]; abel]
  abel

end SFBounds
end CoreLean

end
