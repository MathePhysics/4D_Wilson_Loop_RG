/-
`lem:domain-difference`(iii) of BALABAN_CORE.tex on the fine model, the first bound, in the form of an assembly from its
inputs: for `y' ∈ 𝐁 ∩ □̃^1` and a `0`-form `g` supported in `Ω_D^□` (in the core, in `Δ(y')`), with
`|(G'_□g)(z')| ≤ B_s a^□(z')² e^{-ρ'd(y^□(z'), y')}‖g‖`, and the block bound `(B_{G'}, 2, ρ)` of `G'`,
`|((G' - G'_□)g)(x)| ≤ B_{G'}a_{j(y)}² · 32B_se^{6ρ'}‖g‖ · e^{-(ρ'-ρ)(M/L³-2)} · e^{-½ρd(y, y')} · c` for `x ∈ Δ(y)`,
where `Σ_{y''}e^{-½ρd(y, y'')} ≤ c`.

The proof is the core's: `G'g - G'_□g = -G'Z_□w`, `w = G'_□g` (`domain_diff_ii`); `Z_□w` vanishes on the blocks within
`□̃^2` (`Zq_zero_near`) and is at most `32B_se^{6ρ'}e^{-ρ'd(y'', y')}‖g‖` on the block of `y''`
(`Zq_bound`, the points of `eq:domain-difference-values` being within the weighted distance `6` of `y''`); a block
which reaches outside `□̃^2` has `d(y'', y') ≥ M/L³ - 2` (`dF_far_cube`); and the chain is summed at the rate `½ρ`.

* `exp_chain_far`, `diff_value_of`.
-/
module

public import CoreLean.WalkCubeDistF

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The exponential of a chain with a far second link:
`e^{-ρd₁}e^{-ρ'd₂} ≤ e^{-(ρ'-ρ)M_t}e^{-½ρd}e^{-½ρd₁}` for `d ≤ d₁ + d₂`, `M_t ≤ d₂`, `0 ≤ ρ ≤ ρ'`, `d₁ ≥ 0`. -/
lemma exp_chain_far {ρ ρ' d d₁ d₂ Mt : ℝ} (hρ : 0 ≤ ρ) (hρρ : ρ ≤ ρ') (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hd : d ≤ d₁ + d₂) (hM : Mt ≤ d₂) :
    Real.exp (-(ρ * d₁)) * Real.exp (-(ρ' * d₂)) ≤
      Real.exp (-((ρ' - ρ) * Mt)) * Real.exp (-(ρ / 2 * d)) * Real.exp (-(ρ / 2 * d₁)) := by
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 : (ρ' - ρ) * Mt ≤ (ρ' - ρ) * d₂ := mul_le_mul_of_nonneg_left hM (by linarith)
  have h2 : ρ * d ≤ ρ * (d₁ + d₂) := mul_le_mul_of_nonneg_left hd hρ
  have h3 : 0 ≤ ρ * d₁ := mul_nonneg hρ hd₁
  have h4 : 0 ≤ ρ * d₂ := mul_nonneg hρ hd₂
  nlinarith

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
include hq in
/-- **`lem:domain-difference`(iii), the bound of `(G' - G'_□)g`**, from its inputs. -/
theorem diff_value_of [NeZero N] (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq ((cubeT hM hR hq hme heM).toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf (cubeT hM hR hq hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf (cubeT hM hR hq hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hK : IsUnit (CompressedInverse.ckern (piD (cubeD (S := S) hM hR hq hme heM))
      (DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U))))
    (hΔ : IsUnit (DeltaC S U)) {BG ρ c : ℝ} (hBG : 0 ≤ BG) (hρ : 0 ≤ ρ)
    (hG : ∀ (μ : Site (SequenceAverages.N0 S) → Mat) (y : Bp S),
      nrmB S (Ring.inverse (DeltaC S U) μ) y ≤
        BG * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) * ∑ y' : Bp S, Real.exp (-(ρ * S.dF y.1 y'.1)) * nrmB S μ y')
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * S.dF y.1 z.1)) ≤ c)
    (hdS : ∀ z, S.dF z (bc S.toDomSeq z) ≤ 2) (hdT : ∀ z, S.dF z (bc (cubeT hM hR hq hme heM).toDomSeq z) ≤ 2)
    (hdn : ∀ z μ, S.dF z (z + unit _ μ) ≤ 2 ∧ S.dF z (z - unit _ μ) ≤ 2) (hR1 : 1 ≤ S.R)
    (g : Site (SequenceAverages.N0 S) → Mat) (hg : ∀ x, x ∉ cubeD (S := S) hM hR hq hme heM → g x = 0)
    {y' : Site (SequenceAverages.N0 S)} (hy'c : dist (S.ef y') (cubeC hM hR (q := q)) ≤ 2 * sM S q.1)
    (hy'sc : (S.toDomSeq).sc y' ≤ (q.1 : ℕ) + 1) {Bs ρ' gs : ℝ} (hBs : 0 ≤ Bs) (hgs : 0 ≤ gs) (hρρ : ρ ≤ ρ')
    (hw : ∀ z', ‖Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
        (cubeD (S := S) hM hR hq hme heM) g z'‖ ≤
      Bs * (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') *
        Real.exp (-(ρ' * S.dF (bc (cubeT hM hR hq hme heM).toDomSeq z') y')) * gs)
    (y : Bp S) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1) :
    ‖(Ring.inverse (DeltaC S U) g -
        @id (Site (SequenceAverages.N0 S) → Mat)
          (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
            (cubeD (S := S) hM hR hq hme heM) g)) x‖ ≤
      BG * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) *
        (32 * (Bs * Real.exp (6 * ρ') * gs) * Real.exp (-((ρ' - ρ) * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) *
          Real.exp (-(ρ / 2 * S.dF y.1 y')) * c) := by
  classical
  have hρ' : 0 ≤ ρ' := hρ.trans hρρ
  have hdF0 : ∀ a b, 0 ≤ S.dF a b := fun a b => ENNReal.toReal_nonneg
  set w := Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
    (cubeD (S := S) hM hR hq hme heM) g with hwd
  set K := 32 * (Bs * Real.exp (6 * ρ') * gs) with hKd
  set E := Real.exp (-((ρ' - ρ) * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) with hEd
  have hK0 : 0 ≤ K := by positivity
  -- `w` vanishes outside `Ω_D^□`
  have hww : ∀ z, z ∉ cubeD (S := S) hM hR hq hme heM → w z = 0 := fun z hz => by
    have e1 : w z = piD (N := N) (n := SequenceAverages.N0 S) (cubeD (S := S) hM hR hq hme heM)
        (Ring.inverse (CompressedInverse.ckern (piD (cubeD (S := S) hM hR hq hme heM))
          (DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U))) g) z := rfl
    rw [e1]
    exact (piD_apply (N := N) (n := SequenceAverages.N0 S) _ _ z).trans (if_neg hz)
  -- the bound of `w` at the points within the weighted distance `6` of a point `y''`
  have hkey : ∀ (y'' z' : Site (SequenceAverages.N0 S)),
      S.dF y'' (bc (cubeT hM hR hq hme heM).toDomSeq z') ≤ 6 →
      ‖w z'‖ ≤ (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') *
        (Bs * Real.exp (6 * ρ') * Real.exp (-(ρ' * S.dF y'' y')) * gs) := by
    intro y'' z' hd
    refine (hw z').trans ?_
    have ht := S.dF_triangle y'' (bc (cubeT hM hR hq hme heM).toDomSeq z') y'
    have hexp : Real.exp (-(ρ' * S.dF (bc (cubeT hM hR hq hme heM).toDomSeq z') y')) ≤
        Real.exp (6 * ρ') * Real.exp (-(ρ' * S.dF y'' y')) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (show S.dF y'' y' ≤ 6 + S.dF (bc (cubeT hM hR hq hme heM).toDomSeq z') y' by
        linarith) hρ'
      linarith
    have hLp : (0 : ℝ) ≤ (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') := by positivity
    calc Bs * (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') *
          Real.exp (-(ρ' * S.dF (bc (cubeT hM hR hq hme heM).toDomSeq z') y')) * gs
        ≤ Bs * (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') *
          (Real.exp (6 * ρ') * Real.exp (-(ρ' * S.dF y'' y'))) * gs := by gcongr
      _ = _ := by ring
  -- the bound of `Z_□w` on the block of `y''`
  have hZ1 : ∀ y'' : Bp S, nrmB S (Zq hM hR hq hme heM U w) y'' ≤ K * Real.exp (-(ρ' * S.dF y''.1 y')) := by
    intro y''
    have hP0 : 0 ≤ Bs * Real.exp (6 * ρ') * Real.exp (-(ρ' * S.dF y''.1 y')) * gs := by positivity
    refine nrmB_le_of (by positivity) fun z hz => ?_
    have hbz : bc S.toDomSeq z = y''.1 := bc_of_mem_blk S.toDomSeq y''.2 hz
    have hdz : S.dF y''.1 z ≤ 2 := by rw [S.dF_comm, ← hbz]; exact hdS z
    have h := Zq_bound hM hR hq hme heM U hU hWS hWT w hww z hP0
      (fun z' hz' => hkey y''.1 z' (by
        have hb' : bc S.toDomSeq z' = y''.1 := by
          rw [hbz] at hz'; exact bc_of_mem_blk S.toDomSeq y''.2 hz'
        have h1 : S.dF y''.1 z' ≤ 2 := by rw [S.dF_comm, ← hb']; exact hdS z'
        have h2 := hdT z'
        have h3 := S.dF_triangle y''.1 z' (bc (cubeT hM hR hq hme heM).toDomSeq z')
        linarith))
      (fun z' hz' => hkey y''.1 z' (by
        have hb' : bc (cubeT hM hR hq hme heM).toDomSeq z' = bc (cubeT hM hR hq hme heM).toDomSeq z :=
          bc_of_mem_blk (cubeT hM hR hq hme heM).toDomSeq (bc_mem_detB (cubeT hM hR hq hme heM) z) hz'
        rw [show S.dF y''.1 (bc (cubeT hM hR hq hme heM).toDomSeq z') =
            S.dF y''.1 (bc (cubeT hM hR hq hme heM).toDomSeq z) from congrArg (S.dF y''.1) hb']
        have h2 := hdT z
        have h3 := S.dF_triangle y''.1 z (bc (cubeT hM hR hq hme heM).toDomSeq z)
        linarith))
      (fun μ => ⟨hkey y''.1 _ (by
          have h2 := hdT (z + unit _ μ)
          have h3 := S.dF_triangle y''.1 z (z + unit _ μ)
          have h4 := S.dF_triangle y''.1 (z + unit _ μ) (bc (cubeT hM hR hq hme heM).toDomSeq (z + unit _ μ))
          have h5 := (hdn z μ).1
          linarith),
        hkey y''.1 _ (by
          have h2 := hdT (z - unit _ μ)
          have h3 := S.dF_triangle y''.1 z (z - unit _ μ)
          have h4 := S.dF_triangle y''.1 (z - unit _ μ) (bc (cubeT hM hR hq hme heM).toDomSeq (z - unit _ μ))
          have h5 := (hdn z μ).2
          linarith)⟩)
    refine h.trans (le_of_eq ?_)
    simp only [hKd]; ring
  -- the terms of the chain
  have hterm : ∀ y'' : Bp S, Real.exp (-(ρ * S.dF y.1 y''.1)) * nrmB S (Zq hM hR hq hme heM U w) y'' ≤
      K * E * Real.exp (-(ρ / 2 * S.dF y.1 y')) * Real.exp (-(ρ / 2 * S.dF y.1 y''.1)) := by
    intro y''
    by_cases hfar : ∃ z ∈ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1, 3 * sM S q.1 < dist (S.ef z) (cubeC hM hR (q := q))
    · obtain ⟨z, hz, hzf⟩ := hfar
      have hMt := dF_far_cube hR1 (j := (q.1 : ℕ)) hy'sc hy'c y''.2 hz hzf
      have hch := exp_chain_far (d := S.dF y.1 y') (d₁ := S.dF y.1 y''.1) (d₂ := S.dF y''.1 y') hρ hρρ (hdF0 _ _)
        (hdF0 _ _) (S.dF_triangle _ _ _) hMt
      calc Real.exp (-(ρ * S.dF y.1 y''.1)) * nrmB S (Zq hM hR hq hme heM U w) y''
          ≤ Real.exp (-(ρ * S.dF y.1 y''.1)) * (K * Real.exp (-(ρ' * S.dF y''.1 y'))) :=
            mul_le_mul_of_nonneg_left (hZ1 y'') (Real.exp_pos _).le
        _ = K * (Real.exp (-(ρ * S.dF y.1 y''.1)) * Real.exp (-(ρ' * S.dF y''.1 y'))) := by ring
        _ ≤ K * (E * Real.exp (-(ρ / 2 * S.dF y.1 y')) * Real.exp (-(ρ / 2 * S.dF y.1 y''.1))) :=
            mul_le_mul_of_nonneg_left hch hK0
        _ = _ := by ring
    · push_neg at hfar
      have h0 : nrmB S (Zq hM hR hq hme heM U w) y'' = 0 :=
        le_antisymm (nrmB_le_of le_rfl fun z hz => by
          rw [Zq_zero_near hM hR hq hme heM U w (hfar z hz), norm_zero]) (nrmB_nonneg _ _)
      rw [h0, mul_zero]
      positivity
  -- the assembly
  have hdiff := domain_diff_ii hM hR hq hme heM U hK hΔ g hg
  rw [hdiff, Pi.neg_apply, norm_neg]
  refine (norm_le_nrmB _ y hx).trans ((hG _ y).trans ?_)
  have hLy : (0 : ℝ) ≤ BG * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hLy
  calc ∑ y'' : Bp S, Real.exp (-(ρ * S.dF y.1 y''.1)) * nrmB S (Zq hM hR hq hme heM U w) y''
      ≤ ∑ y'' : Bp S, K * E * Real.exp (-(ρ / 2 * S.dF y.1 y')) * Real.exp (-(ρ / 2 * S.dF y.1 y''.1)) :=
        Finset.sum_le_sum fun y'' _ => hterm y''
    _ = K * E * Real.exp (-(ρ / 2 * S.dF y.1 y')) * ∑ y'' : Bp S, Real.exp (-(ρ / 2 * S.dF y.1 y''.1)) := by
        rw [Finset.mul_sum]
    _ ≤ K * E * Real.exp (-(ρ / 2 * S.dF y.1 y')) * c :=
        mul_le_mul_of_nonneg_left (hsum y) (by positivity)

end WalkLocal
end CoreLean

end
