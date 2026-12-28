module

public import CoreLean.VW4e2
public import CoreLean.VW4f2b

@[expose] public section

/-! # `lem:vertex-walks`(ii): the `0`-form of a term of the second and third items depends on `𝐉` only

BALABAN_CORE.tex, proof of `lem:vertex-walks`(ii) (l. 10233–10247): `θ_□(λ) = ½θ(0, h_□²λ)` and `θ_□(A) = ½θ(h_□²A, 0)`
with `θ = -iΔ_𝐔[ψ, λ₂] + k₀ + Σ_μD^*_μk_μ` (`eq:vertex-theta`), which depends on `K`, `ψ`, `p` through `𝐉` only
(`thetaK_eq`, at antisymmetric `K`). The summands of one index are `a₀²W π(½k₀)`, `a₀W D^*_{1,μ}π(½k_μ)` and
`W Δ_1 π(-(i/2)[ψ, λ₂])` for the transposed walk `W = G'^T_ω`; at a configuration in `G^c` the projection `π` commutes
with `D^*_μ` and `Δ_𝐔` (`pi_Dbw`, `pi_Lap`), `D^*_{1,μ} = a₀D^*_{a₀,μ}`, `Δ_1 = a₀²Δ_{a₀}`, and the sum is
`a₀²W π(½θ)` (`theta_sum`, `theta_sumA`). The `1`-form of `𝓜_□λ` is `½m(h_□²λ)` (`fSource_M`), a function of `𝐔`
and `𝐉` (`fSource_MopL`).
* `Dbw_smul_a`, `Dbw_one_eq`, `Lap_one_eq`, `theta_sum`, `theta_sumA`, `fSource_MopL`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds PairConcrete

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F0" => Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)

variable {G : GaugeGroup N} (hG : G.LieInput)

omit [NeZero N] in
lemma Dbw_smul_a (a : ℂ) (U : Config N (SequenceAverages.N0 S)) (μ : Fin 4) (s : ℂ) (v : F0) :
    Dbw a U μ (s • v) = s • Dbw a U μ v := by
  funext x
  simp only [Dbw, Pi.smul_apply, Ad_smul, ← smul_sub, smul_comm s]

omit [NeZero N] in
lemma Dbw_one_eq (U : Config N (SequenceAverages.N0 S)) (μ : Fin 4) (v : F0) :
    Dbw 1 U μ v = aC S • Dbw (aC S) U μ v := by
  rw [Dbw_scale (aC S), smul_smul, mul_inv_cancel₀ (aC_ne S), one_smul]

omit [NeZero N] in
lemma Lap_one_eq (U : Config N (SequenceAverages.N0 S)) (v : F0) : Lap 1 U v = aC S ^ 2 • Lap (aC S) U v := by
  funext x
  rw [Pi.smul_apply, Lap_scale' S (aC S) U v x, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 (aC_ne S)), one_smul]

/-- **The three summands of the index `(ω, □, ι)`** sum to `a₀²Wπ(½θ)`, `θ` formed from `𝐉`. -/
theorem theta_sum (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.complexified)
    (K : Form2 N (SequenceAverages.N0 S)) (hK : ∀ μ ν x, K ν μ x = -K μ ν x) (ψ : F0) (p : F1)
    (W : Module.End ℂ F0) (l : F0) :
    let a := aC S
    let π := piL hG S
    a ^ 2 • W (π ((1 / 2 : ℂ) • k0V a U 0 l K ψ p)) +
        (a • W (DbwL S U 0 (π ((1 / 2 : ℂ) • kV a U 0 l K ψ p 0))) +
          (a • W (DbwL S U 1 (π ((1 / 2 : ℂ) • kV a U 0 l K ψ p 1))) +
            (a • W (DbwL S U 2 (π ((1 / 2 : ℂ) • kV a U 0 l K ψ p 2))) +
              a • W (DbwL S U 3 (π ((1 / 2 : ℂ) • kV a U 0 l K ψ p 3)))))) +
        W (Lap 1 U (π (fun x => (-(I / 2)) • brk (ψ x) (l x)))) =
      a ^ 2 • W (π ((1 / 2 : ℂ) • thetaJ a U (Ds2 a U K + D0 a U ψ + p) 0 l)) := by
  intro a π
  have hDb : ∀ μ (v : F0), DbwL S U μ (π v) = a • π (Dbw a U μ v) := by
    intro μ v
    rw [show DbwL S U μ (π v) = Dbw 1 U μ (π v) from funext fun x => DbwL_apply S U μ (π v) x,
      ← pi_Dbw hG 1 U hU μ v, Dbw_one_eq, map_smul]
  have hL : ∀ v : F0, Lap 1 U (π v) = a ^ 2 • π (Lap a U v) := by
    intro v
    rw [← pi_Lap hG 1 U hU v, Lap_one_eq, map_smul]
  have hw : (fun x => (-(I / 2)) • brk (ψ x) (l x)) = (-(I / 2)) • (fun x => brk (ψ x) (l x)) := rfl
  rw [← thetaK_eq (SequenceAverages.a0_pos S) U K hK ψ p 0 l]
  simp only [hDb, hL, hw, thetaK, Ds1L_apply, Ds1_sum, Lap_smul_a, Dbw_smul_a, map_add, map_smul, map_sum,
    Fin.sum_univ_four, smul_add]
  module

/-- **The summands of the index `(ω, □)`** sum to `a₀²Wπ(½θ(h_□²A, 0))`. -/
theorem theta_sumA (U : Config N (SequenceAverages.N0 S)) (hU : ∀ μ x, U μ x ∈ G.complexified)
    (K : Form2 N (SequenceAverages.N0 S)) (hK : ∀ μ ν x, K ν μ x = -K μ ν x) (ψ : F0) (p : F1)
    (W : Module.End ℂ F0) (A : F1) :
    let a := aC S
    let π := piL hG S
    a ^ 2 • W (π ((1 / 2 : ℂ) • k0V a U A 0 K ψ p)) +
        (a • W (DbwL S U 0 (π ((1 / 2 : ℂ) • kV a U A 0 K ψ p 0))) +
          (a • W (DbwL S U 1 (π ((1 / 2 : ℂ) • kV a U A 0 K ψ p 1))) +
            (a • W (DbwL S U 2 (π ((1 / 2 : ℂ) • kV a U A 0 K ψ p 2))) +
              a • W (DbwL S U 3 (π ((1 / 2 : ℂ) • kV a U A 0 K ψ p 3)))))) =
      a ^ 2 • W (π ((1 / 2 : ℂ) • thetaJ a U (Ds2 a U K + D0 a U ψ + p) A 0)) := by
  intro a π
  have hDb : ∀ μ (v : F0), DbwL S U μ (π v) = a • π (Dbw a U μ v) := by
    intro μ v
    rw [show DbwL S U μ (π v) = Dbw 1 U μ (π v) from funext fun x => DbwL_apply S U μ (π v) x,
      ← pi_Dbw hG 1 U hU μ v, Dbw_one_eq, map_smul]
  have h0 : Lap a U (fun x => brk (ψ x) ((0 : F0) x)) = 0 := by
    rw [show (fun x => brk (ψ x) ((0 : F0) x)) = (0 : ℂ) • (fun x => brk (ψ x) ((0 : F0) x)) by
      funext x; simp [brk], Lap_smul_a, zero_smul]
  have hT : thetaK a U K ψ p A 0 = k0V a U A 0 K ψ p + Ds1L a U (kV a U A 0 K ψ p) := by
    unfold thetaK
    rw [h0, smul_zero, zero_add]
  rw [← thetaK_eq (SequenceAverages.a0_pos S) U K hK ψ p A 0]
  change _ = a ^ 2 • W (π ((1 / 2 : ℂ) • thetaK a U K ψ p A 0))
  rw [hT]
  simp only [hDb, Ds1L_apply, Ds1_sum, Dbw_smul_a, map_add, map_smul, map_sum, Fin.sum_univ_four, smul_add]
  module


/-- **The `1`-form of `𝓜_□λ`** is `½m(h_□²λ)`, a function of `𝐔` and `𝐉`. -/
lemma fSource_MopL {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (q : Cube S hM hR) (Φ : Quad S N) (l : F0) :
    fSource Φ.U ((LinearMap.toContinuousLinearMap (MopL hD q Φ)) l) =
      (1 / 2 : ℂ) • mVert (aC S) Φ.U Φ.J (hhL hD q l) := by
  rw [MopL_apply]
  exact fSource_M Φ.U Φ.K Φ.ψ Φ.p (hhL hD q l)

end WalkFamilies
end CoreLean

end
