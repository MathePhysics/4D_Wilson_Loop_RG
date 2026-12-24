/-
The domain differences in the form of the hypotheses `hD1`, `hD2` of `lem:projection-difference`(iii) in
BALABAN_CORE.tex, on the fine model, from the pointwise bounds of `lem:domain-difference`(iii) at the walk configuration
(`domain_diff_iii_D`, `domain_diff_iii_val`, `domain_diff_iii_Dsrc`): the operators `G'`, `G'_□` of the concrete layer are
`a₀²π_𝔤Δ'_𝖺(𝐔)^{-1}`, `a₀²π_𝔤G'_□` (`pi_facts_univ`, `pi_facts`), and for the source `𝒟g` the factor
`a_{j(y)}a_{j(y'')}^{-1}` is at most `Le^{εd(y, y'')}` (`pow_sc_le_dF`, `ε = log L/(RM)`).

* `diff_pi_eq`; `hD1_of`, `hD2_of`, `hD2src_of`.
-/
module

public import CoreLean.WalkProjInstG

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

/-- **`G' - G'_□ = a₀²π_𝔤(Δ'_𝖺(𝐔)^{-1} - G'_□)`** on a function. -/
lemma diff_pi_eq [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hGpS : ∀ v, Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Ring.inverse (DeltaC S U) v))
    (hGpT : ∀ v, GpT hM hR hq hme heM hG U v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Gp' (TT).toDomSeq U (Wf TT U)
        (cubeD (S := S) hM hR hq hme heM) v))
    (g : Site (SequenceAverages.N0 S) → Mat) :
    (GpS hG U - GpT hM hR hq hme heM hG U) g = ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ
      (Ring.inverse (DeltaC S U) g - @id (Site (SequenceAverages.N0 S) → Mat) (Gp' (TT).toDomSeq U (Wf TT U) (cubeD (S := S) hM hR hq hme heM) g)) := by
  rw [LinearMap.sub_apply, map_sub, smul_sub]
  exact congrArg₂ (· - ·) (hGpS g) (hGpT g)

/-- **`hD1` from the pointwise bound of `𝒟(Δ'_𝖺(𝐔)^{-1} - G'_□)`.** -/
theorem hD1_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hGpS : ∀ v, Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Ring.inverse (DeltaC S U) v))
    (hGpT : ∀ v, GpT hM hR hq hme heM hG U v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Gp' (TT).toDomSeq U (Wf TT U)
        (cubeD (S := S) hM hR hq hme heM) v))
    (b : Bool) (κ : Fin 4) (Y : Finset (Bp S)) {K κ1 : ℝ} (hK : 0 ≤ K)
    (hdd : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ Y → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ (y : Bp S) {x : Site (SequenceAverages.N0 S)}, x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1 →
        ‖Dd b U κ (Ring.inverse (DeltaC S U) g -
          @id (Site (SequenceAverages.N0 S) → Mat) (Gp' (TT).toDomSeq U (Wf TT U) (cubeD (S := S) hM hR hq hme heM) g)) x‖ ≤
          K * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 * Real.exp (-(κ1 * S.dF y.1 y''.1)) * gs) :
    ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ Y → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ inF hM hR (q := q), nrmB S ((DdL b U κ * (GpS hG U - GpT hM hR hq hme heM hG U)) g) y ≤
        (SequenceAverages.a0 S) ^ 2 * Real.sqrt N * K * aB S y ^ (1 : ℤ) * Real.exp (-(κ1 * dB S y y'')) * gs := by
  intro g y'' hy'' gs hgs hsupp hgb y _
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hL0 : (0 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by positivity
  rw [mul_apply_eq_comp, DdL_apply, diff_pi_eq hM hR hq hme heM hG U hGpS hGpT, Dd_smul', Dd_comm_pi hG U hU]
  refine (nrmB_Gp_le hG _ y).trans ?_
  have h := nrmB_le_of (by positivity) fun x hx => hdd g y'' hy'' hgs hsupp hgb y hx
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  unfold aB dB
  rw [zpow_one]
  ring

/-- **`hD2` from the pointwise bound of `Δ'_𝖺(𝐔)^{-1} - G'_□`.** -/
theorem hD2_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hGpS : ∀ v, Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Ring.inverse (DeltaC S U) v))
    (hGpT : ∀ v, GpT hM hR hq hme heM hG U v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Gp' (TT).toDomSeq U (Wf TT U)
        (cubeD (S := S) hM hR hq hme heM) v))
    (Y : Finset (Bp S)) {K κ2 : ℝ} (hK : 0 ≤ K)
    (hdd : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ Y → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ (y : Bp S) {x : Site (SequenceAverages.N0 S)}, x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1 →
        ‖(Ring.inverse (DeltaC S U) g -
          @id (Site (SequenceAverages.N0 S) → Mat) (Gp' (TT).toDomSeq U (Wf TT U) (cubeD (S := S) hM hR hq hme heM) g)) x‖ ≤
          K * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) * Real.exp (-(κ2 * S.dF y.1 y''.1)) * gs) :
    ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ Y → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ inF hM hR (q := q), nrmB S ((GpS hG U - GpT hM hR hq hme heM hG U) g) y ≤
        (SequenceAverages.a0 S) ^ 2 * Real.sqrt N * K * aB S y ^ (2 : ℤ) * Real.exp (-(κ2 * dB S y y'')) * gs := by
  intro g y'' hy'' gs hgs hsupp hgb y _
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hL0 : (0 : ℝ) ≤ (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) := by positivity
  rw [diff_pi_eq hM hR hq hme heM hG U hGpS hGpT]
  refine (nrmB_Gp_le hG _ y).trans ?_
  have h := nrmB_le_of (by positivity) fun x hx => hdd g y'' hy'' hgs hsupp hgb y hx
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  unfold aB dB
  rw [show ((S.L : ℝ) ^ (S.toDomSeq).sc y.1) ^ (2 : ℤ) = (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) by
    rw [zpow_ofNat, ← pow_mul, mul_comm]]
  ring

/-- **`hD2` with the source `𝒟g`**, from the pointwise bound of `(Δ'_𝖺(𝐔)^{-1} - G'_□)𝒟`: the factor
`a_{j(y)}²a_{j(y'')}^{-1} ≤ La_{j(y)}e^{εd(y, y'')}` costs the rate `ε = log L/(RM)`. -/
theorem hD2src_of [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hGpS : ∀ v, Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Ring.inverse (DeltaC S U) v))
    (hGpT : ∀ v, GpT hM hR hq hme heM hG U v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Gp' (TT).toDomSeq U (Wf TT U)
        (cubeD (S := S) hM hR hq hme heM) v))
    (b : Bool) (κ : Fin 4) (Y : Finset (Bp S)) {K κ2 : ℝ} (hK : 0 ≤ K)
    (hdd : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ Y → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ (y : Bp S) {x : Site (SequenceAverages.N0 S)}, x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1 →
        ‖(Ring.inverse (DeltaC S U) (Dd b U κ g) -
          @id (Site (SequenceAverages.N0 S) → Mat) (Gp' (TT).toDomSeq U (Wf TT U) (cubeD (S := S) hM hR hq hme heM) (Dd b U κ g))) x‖ ≤
          K * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) * ((S.L : ℝ) ^ (S.toDomSeq).sc y''.1)⁻¹ *
            Real.exp (-(κ2 * S.dF y.1 y''.1)) * gs) :
    ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y'' : Bp S), y'' ∈ Y → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ inF hM hR (q := q), nrmB S ((GpS hG U - GpT hM hR hq hme heM hG U) (DdL b U κ g)) y ≤
        (SequenceAverages.a0 S) ^ 2 * Real.sqrt N * (K * S.L) * aB S y ^ (1 : ℤ) *
          Real.exp (-((κ2 - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * dB S y y'')) * gs := by
  intro g y'' hy'' gs hgs hsupp hgb y _
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLy : (0 : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by positivity
  have hLy'' : (0 : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y''.1 := by positivity
  set ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  have hrat := (pow_sc_le_dF S y.1 y''.1).2
  -- the pointwise bound in the form with `a_{j(y)}`
  have hpt : ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1,
      ‖(Ring.inverse (DeltaC S U) (Dd b U κ g) -
          @id (Site (SequenceAverages.N0 S) → Mat) (Gp' (TT).toDomSeq U (Wf TT U) (cubeD (S := S) hM hR hq hme heM) (Dd b U κ g))) x‖ ≤
        K * S.L * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 * Real.exp (-((κ2 - ε) * S.dF y.1 y''.1)) * gs := by
    intro x hx
    refine (hdd g y'' hy'' hgs hsupp hgb y hx).trans ?_
    have hE : Real.exp (-((κ2 - ε) * S.dF y.1 y''.1)) =
        Real.exp (ε * S.dF y.1 y''.1) * Real.exp (-(κ2 * S.dF y.1 y''.1)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hE]
    have key : (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) * ((S.L : ℝ) ^ (S.toDomSeq).sc y''.1)⁻¹ ≤
        S.L * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 * Real.exp (ε * S.dF y.1 y''.1) := by
      calc (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) * ((S.L : ℝ) ^ (S.toDomSeq).sc y''.1)⁻¹
          ≤ (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) *
              (S.L * ((S.L : ℝ) ^ (S.toDomSeq).sc y.1)⁻¹ * Real.exp (ε * S.dF y.1 y''.1)) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = S.L * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 * Real.exp (ε * S.dF y.1 y''.1) := by
            rw [show 2 * (S.toDomSeq).sc y.1 = (S.toDomSeq).sc y.1 + (S.toDomSeq).sc y.1 by ring, pow_add]
            field_simp
    have hEp := (Real.exp_pos (-(κ2 * S.dF y.1 y''.1))).le
    calc K * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) * ((S.L : ℝ) ^ (S.toDomSeq).sc y''.1)⁻¹ *
          Real.exp (-(κ2 * S.dF y.1 y''.1)) * gs
        = K * ((S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) * ((S.L : ℝ) ^ (S.toDomSeq).sc y''.1)⁻¹) *
          Real.exp (-(κ2 * S.dF y.1 y''.1)) * gs := by ring
      _ ≤ K * (S.L * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 * Real.exp (ε * S.dF y.1 y''.1)) *
          Real.exp (-(κ2 * S.dF y.1 y''.1)) * gs := by gcongr
      _ = _ := by ring
  rw [DdL_apply, diff_pi_eq hM hR hq hme heM hG U hGpS hGpT]
  refine (nrmB_Gp_le hG _ y).trans ?_
  have h := nrmB_le_of (by positivity) hpt
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  unfold aB dB
  rw [zpow_one]
  ring

end WalkLocal
end CoreLean

end
