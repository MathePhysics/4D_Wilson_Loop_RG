/-
The factors of the walks with differences on both sides on the blocks of the given sequence, with constants uniform in
the cube and the scale (BALABAN_CORE.tex, `lem:walk-units`(iii), `eq:unit-second-bounds`, first line): for `λ`
supported in `Δ̃(y')` with `‖λ‖_∞ ≤ F` and the Hölder norm `H_λ` at the scale `j(y')`,
`[𝒟F_□𝒟'λ]_y ≤ √N K_D(F + H_λ)e^{-(7/8)δd(y, y')}` and `[E_□𝒟'λ]_z ≤ √N K_E a_{j(z)}^{-1}(F + H_λ)e^{-(7/8)δd(z, y')}`;
both vanish unless `y'` is a point of `ptsQt` (`h_□𝒟'λ = 0` otherwise), and they vanish on the blocks outside `ptsQ`.
The uniformity: `m₁a_j ≤ K₁`, `m₂a_j² ≤ K₂` for the scales `j ≤ j(□) + 1` of the points of `ptsQ` and of `ptsQt`
(`mh1_le`, `mh2_le`, `ptsQt_scale`), and `KDV1` is linear in its two arguments.

* `KDV1_lin`, `KDV1_le`, `ptsQt_scale`;
* `Ffac_of_hmul_zero`, `Efac_of_hmul_zero`;
* `KDu`, `KEu`, `DDF_fac`, `EDF_fac`.
-/
module

public import CoreLean.WalkUnitsSecS
public import CoreLean.WalkUnitsW

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator
open Matrix

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

lemma KDV1_lin (T : SeqDom) (N : ℕ) (δ α₁ β Λ Λm : ℝ) :
    KDV1 T N δ α₁ β Λ Λm = Λ * KDV1 T N δ α₁ β 1 0 + Λm * KDV1 T N δ α₁ β 0 1 := by
  unfold KDV1 Lw; ring

/-- **`KDV1` by its value at `(1, 1)`.** -/
lemma KDV1_le (T : SeqDom) {δ α₁ β Λ Λm : ℝ} (hδ : 0 ≤ δ) (hα : 0 ≤ α₁) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hΛ : 0 ≤ Λ) (hΛm : 0 ≤ Λm) :
    KDV1 T N δ α₁ β Λ Λm ≤ KDV1 T N δ α₁ β 1 1 * (Λ + Λm) := by
  have hC0 : 0 ≤ SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β :=
    C2nd_nonneg T hδ (by unfold Csc; positivity) (by positivity) hα hβ0 hβ1 1
  have hNW : 0 ≤ NW T := by unfold NW; positivity
  have h10 : 0 ≤ KDV1 T N δ α₁ β 1 0 := by unfold KDV1 Lw; positivity
  have h01 : 0 ≤ KDV1 T N δ α₁ β 0 1 := by unfold KDV1 Lw; positivity
  have e11 : KDV1 T N δ α₁ β 1 1 = KDV1 T N δ α₁ β 1 0 + KDV1 T N δ α₁ β 0 1 := by
    rw [KDV1_lin T N δ α₁ β 1 1]; ring
  rw [KDV1_lin T N δ α₁ β Λ Λm, e11]
  nlinarith [mul_nonneg hΛ h01, mul_nonneg hΛm h10]

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

include hq in
/-- **The points of `ptsQt` have scales at most `j(□) + 1`.** -/
lemma ptsQt_scale (hM3 : 3 ≤ S.mM) {y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ ptsQt hM hR (q := q)) :
    (S.toDomSeq).sc y' ≤ (q.1 : ℕ) + 1 := by
  have h0 : (Blocks.dinf y' y' : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y' := by
    rw [dinf_self'' S y']; push_cast; positivity
  have h1 := near_of_ptsQt hM hR hq hM3 hy' h0
  have hs := sM_pos (S := S) q.1
  exact sc_le_of_near hM hR hq (by linarith)

/-- `F_□μ = 0` when `h_□μ = 0`. -/
lemma Ffac_of_hmul_zero [NeZero N] (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx)
    {μ : Site (SequenceAverages.N0 S) → Mat} (h0 : hmul (hW S hM hR q) μ = 0) :
    Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ = 0 := by
  unfold Ffac
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
  rw [show hC (hW S hM hR q) μ = 0 from (hC_apply _ _).trans h0, map_zero, map_zero]

/-- `E_□μ = 0` when `h_□μ = 0`. -/
lemma Efac_of_hmul_zero [NeZero N] (U : Config N (SequenceAverages.N0 S)) (q : (WalkBridge.toScales S hM hR).Idx)
    {μ : Site (SequenceAverages.N0 S) → Mat} (h0 : hmul (hW S hM hR q) μ = 0) :
    Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q μ = 0 := by
  unfold Efac
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
  rw [show hC (hW S hM hR q) μ = 0 from (hC_apply _ _).trans h0, map_zero, map_zero]

/-- The constant `K₁ = (776 max(C₁, 3)L + 3)L/L^{m_M}` of `mh1_le`. -/
abbrev Km1 (S : SeqDom) (C1 : ℝ) : ℝ := (776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM

/-- The constant `K₂` of `mh2_le`. -/
abbrev Km2 (S : SeqDom) (C1 C2 : ℝ) : ℝ := (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 / (S.L : ℝ) ^ S.mM

/-- The uniform constant of `𝒟F𝒟'`. -/
def KDu (T S : SeqDom) (N : ℕ) (δ α₁ β C1 : ℝ) : ℝ :=
  KDV1 T N δ α₁ β 1 1 * (1 + 12 * S.L * α₁ + Km1 S C1) +
    4 * S.L * Real.exp (7 / 8 * δ * (S.L + 4)) * Cg T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) α₁ * NSf T δ * Km1 S C1 +
    2 * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * NSf T δ * Km1 S C1 +
    2 * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * NSf T δ * Km1 S C1 ^ 2

/-- **`|𝒟F_□𝒟'λ(x)|` with a uniform constant**, `x` in a block of `ptsQ`, `y' ∈ ptsQt`. -/
theorem DDF_fac [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    {C1 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q)) {x : Site (SequenceAverages.N0 S)}
    (hx : bc S.toDomSeq x = y) {y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ ptsQt hM hR (q := q))
    {lam : Site (SequenceAverages.N0 S) → Mat} {F Hl β : ℝ} (hF : 0 ≤ F) (hHl0 : 0 ≤ Hl) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2)
    (hsupp : ∀ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (Blocks.dinf x' y' : ℝ) → lam x' = 0)
    (hbd : ∀ x', ‖lam x'‖ ≤ F)
    (hHl : Transports.holderNorm S.L ((S.toDomSeq).sc y') U β (fun (_ : Unit) => lam) ≤ Hl)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) :
    hs (Dd b U κ (FU hM hR hq hme heM U (Dd b' U ν lam)) x) ≤
      KDu (cubeT hM hR hq hme heM) S N δ α₁ β C1 * (F + Hl) * Real.exp (-(7 / 8 * δ * S.dF y y')) := by
  have h := units_iii_DFD_S hM hR hq hme heM hM3 U B u hu H hGp hbond hC10 hC1 hy hx hy' hF hHl0 hβ0 hβ1 hsupp hbd
    hHl b κ b' ν
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  set T := cubeT hM hR hq hme heM
  have hTL : ((T.L : ℕ) : ℝ) = S.L := rfl
  simp only [hTL]
  have hδ := H.hδ0
  have hα0 := H.hα0
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  set m1 := mh1 hM hR (q := q) C1 with hm1
  have hsy := (ptsQ_scale hM hR hq hM3 hy).2
  have hsy' := ptsQt_scale hM hR hq hM3 hy'
  have hK1y : m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ Km1 S C1 := mh1_le hM hR q C1 hsy
  have hK1y' : m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ Km1 S C1 := mh1_le hM hR q C1 hsy'
  have hs0 := (WalkBridge.toScales S hM hR).s_pos q.1
  have heta := eta_pos (k := S.k) S.Lpos
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hm10 : 0 ≤ m1 := by rw [hm1]; unfold mh1; positivity
  have hK10 : 0 ≤ Km1 S C1 := by unfold Km1; positivity
  have hβ1' : β < 1 := by linarith
  set a := m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y with ha
  set a' := m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y' with ha'
  have ha0 : 0 ≤ a := by positivity
  have ha'0 : 0 ≤ a' := by positivity
  have hcn := consts_nonneg (N := N) H
  have hNS := NSf_nonneg T δ
  have hKD := KDV1_le (N := N) T hδ.le hα0 hβ0 hβ1' hF (show 0 ≤ Hl + 12 * (S.L : ℝ) * α₁ * F + a' * F by positivity)
  have hKD11 : 0 ≤ KDV1 T N δ α₁ β 1 1 := by
    have hC0 : 0 ≤ SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β :=
      C2nd_nonneg T hδ.le (by unfold Csc; positivity) (by positivity) hα0 hβ0 hβ1' 1
    have hNW : 0 ≤ NW T := by unfold NW; positivity
    unfold KDV1 Lw; positivity
  have e : KDV1 T N δ α₁ β F (Hl + 12 * (S.L : ℝ) * α₁ * F + m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y' * F) +
      2 * (S.L : ℝ) * Real.exp (7 / 8 * δ * ((S.L : ℝ) + 4)) * Cg T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) α₁ *
        (S.L : ℝ) ^ (S.toDomSeq).sc y * NSf T δ * (m1 * (2 * F)) +
      m1 * (Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * (S.L : ℝ) ^ (S.toDomSeq).sc y * NSf T δ * (2 * F) +
        Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) * NSf T δ * (m1 * (2 * F))) =
      KDV1 T N δ α₁ β F (Hl + 12 * (S.L : ℝ) * α₁ * F + a' * F) +
        4 * (S.L : ℝ) * Real.exp (7 / 8 * δ * ((S.L : ℝ) + 4)) * Cg T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) α₁ *
          NSf T δ * (a * F) +
        2 * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * NSf T δ * (a * F) +
        2 * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * NSf T δ * (a ^ 2 * F) := by
    rw [ha, ha', pow_mul]; ring
  rw [e]
  unfold KDu
  have hE := (Real.exp_pos (7 / 8 * δ * ((S.L : ℝ) + 4))).le
  have hFH : 0 ≤ F + Hl := by positivity
  have t1 : KDV1 T N δ α₁ β F (Hl + 12 * (S.L : ℝ) * α₁ * F + a' * F) ≤
      KDV1 T N δ α₁ β 1 1 * (1 + 12 * S.L * α₁ + Km1 S C1) * (F + Hl) := by
    refine hKD.trans ?_
    have : a' * F ≤ Km1 S C1 * F := mul_le_mul_of_nonneg_right hK1y' hF
    have h12 : 0 ≤ 12 * (S.L : ℝ) * α₁ := by positivity
    have hX : F + (Hl + 12 * (S.L : ℝ) * α₁ * F + a' * F) ≤ (1 + 12 * S.L * α₁ + Km1 S C1) * (F + Hl) := by
      linarith only [this, mul_nonneg h12 hHl0, mul_nonneg hK10 hHl0]
    calc KDV1 T N δ α₁ β 1 1 * (F + (Hl + 12 * (S.L : ℝ) * α₁ * F + a' * F))
        ≤ KDV1 T N δ α₁ β 1 1 * ((1 + 12 * S.L * α₁ + Km1 S C1) * (F + Hl)) := mul_le_mul_of_nonneg_left hX hKD11
      _ = _ := by ring
  have taF : a * F ≤ Km1 S C1 * (F + Hl) :=
    (mul_le_mul_of_nonneg_right hK1y hF).trans (mul_le_mul_of_nonneg_left (by linarith) hK10)
  have ta2F : a ^ 2 * F ≤ Km1 S C1 ^ 2 * (F + Hl) := by
    have : a ^ 2 ≤ Km1 S C1 ^ 2 := pow_le_pow_left₀ ha0 hK1y 2
    exact (mul_le_mul_of_nonneg_right this hF).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have c1 : 0 ≤ 4 * (S.L : ℝ) * Real.exp (7 / 8 * δ * ((S.L : ℝ) + 4)) * Cg T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) α₁ *
      NSf T δ := by have := hcn.2; positivity
  have c2 : 0 ≤ 2 * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * NSf T δ := by have := hcn.1; positivity
  have u1 := mul_le_mul_of_nonneg_left taF c1
  have u2 := mul_le_mul_of_nonneg_left taF c2
  have u3 := mul_le_mul_of_nonneg_left ta2F c2
  linarith only [t1, u1, u2, u3]


/-- The uniform constant of `E𝒟'`, at `a_{j(z)}^{-1}`. -/
def KEu (T S : SeqDom) (N : ℕ) (δ α₁ β C1 C2 : ℝ) : ℝ :=
  8 * Real.sqrt N * Km1 S C1 * (KDV1 T N δ α₁ β 1 1 * (1 + 12 * S.L * α₁ + Km1 S C1)) +
    32 * Real.sqrt N * S.L * Real.exp (7 / 8 * δ * (S.L + 4)) * Cg T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) α₁ *
      NSf T δ * Km1 S C1 ^ 2 +
    8 * Real.sqrt N * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * NSf T δ * Km2 S C1 C2 +
    8 * Real.sqrt N * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * NSf T δ * (Km2 S C1 C2 * Km1 S C1) +
    8 * Real.sqrt N * Real.sqrt N * Real.sqrt N * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * NSf T δ *
      (Km1 S C1 + Km1 S C1 ^ 2)

/-- **`|E_□𝒟'λ(x)|` with a uniform constant**, `x` in a block of `ptsQ`, `y' ∈ ptsQt`. -/
theorem EDF_fac [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (hDl : piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) (cubeD (S := S) hM hR hq hme heM) *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) =
      piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) (cubeD (S := S) hM hR hq hme heM) *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)
          (Wf (cubeT hM hR hq hme heM) ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)))
    (hDg : DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)
          (Wf (cubeT hM hR hq hme heM) ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)) *
        SFCov.AdL0 (cubeT hM hR hq hme heM) u =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q)) {x : Site (SequenceAverages.N0 S)}
    (hx : bc S.toDomSeq x = y) {y' : Site (SequenceAverages.N0 S)} (hy' : y' ∈ ptsQt hM hR (q := q))
    {lam : Site (SequenceAverages.N0 S) → Mat} {F Hl β : ℝ} (hF : 0 ≤ F) (hHl0 : 0 ≤ Hl) (hβ0 : 0 < β)
    (hβ1 : β ≤ 1 / 2)
    (hsupp : ∀ x', (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (Blocks.dinf x' y' : ℝ) → lam x' = 0)
    (hbd : ∀ x', ‖lam x'‖ ≤ F)
    (hHl : Transports.holderNorm S.L ((S.toDomSeq).sc y') U β (fun (_ : Unit) => lam) ≤ Hl)
    (b' : Bool) (ν : Fin 4) :
    ‖commE S.toDomSeq U (Wf S U) (hW S hM hR q) x
        (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM)
          (hmul (hW S hM hR q) (Dd b' U ν lam)))‖ ≤
      KEu (cubeT hM hR hq hme heM) S N δ α₁ β C1 C2 * (F + Hl) * ((S.L : ℝ) ^ (S.toDomSeq).sc y)⁻¹ *
        Real.exp (-(7 / 8 * δ * S.dF y y')) := by
  have h := units_iii_EDp_S hM hR hq hme heM hM3 U B u hu H hGp hDl hDg hbond hC10 hC1 hC20 hC2 hy hx hy' hF hHl0
    hβ0 hβ1 hsupp hbd hHl b' ν
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  set T := cubeT hM hR hq hme heM
  have hTL : ((T.L : ℕ) : ℝ) = S.L := rfl
  simp only [hTL]
  have hδ := H.hδ0
  have hα0 := H.hα0
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  set m1 := mh1 hM hR (q := q) C1 with hm1
  set m2 := mh2 hM hR (q := q) C1 C2 with hm2
  have hsy := (ptsQ_scale hM hR hq hM3 hy).2
  have hsy' := ptsQt_scale hM hR hq hM3 hy'
  have hK1y : m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y ≤ Km1 S C1 := mh1_le hM hR q C1 hsy
  have hK1y' : m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ Km1 S C1 := mh1_le hM hR q C1 hsy'
  have hK2y : m2 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) ≤ Km2 S C1 C2 := mh2_le hM hR q C1 C2 hC20 hsy
  have hs0 := (WalkBridge.toScales S hM hR).s_pos q.1
  have heta := eta_pos (k := S.k) S.Lpos
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hm10 : 0 ≤ m1 := by rw [hm1]; unfold mh1; positivity
  have hm20 : 0 ≤ m2 := by rw [hm2]; unfold mh2; positivity
  have hK10 : 0 ≤ Km1 S C1 := by unfold Km1; positivity
  have hK20 : 0 ≤ Km2 S C1 C2 := by unfold Km2; positivity
  have hβ1' : β < 1 := by linarith
  set A := (S.L : ℝ) ^ (S.toDomSeq).sc y with hA
  have hA0 : 0 < A := by positivity
  have hm3 : (776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * (A * eta S.L S.k) = m1 * A := by
    rw [hm1]; unfold mh1; ring
  rw [hm3]
  set a := m1 * A with ha
  set a' := m1 * (S.L : ℝ) ^ (S.toDomSeq).sc y' with ha'
  set b2 := m2 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) with hb2
  have ha0 : 0 ≤ a := by positivity
  have ha'0 : 0 ≤ a' := by positivity
  have hb20 : 0 ≤ b2 := by positivity
  have hcn := consts_nonneg (N := N) H
  have hNS := NSf_nonneg T δ
  have hsN := Real.sqrt_nonneg (N : ℝ)
  set KD := KDV1 T N δ α₁ β F (Hl + 12 * (S.L : ℝ) * α₁ * F + a' * F) with hKDdef
  have hKD := KDV1_le (N := N) T hδ.le hα0 hβ0 hβ1' hF (show 0 ≤ Hl + 12 * (S.L : ℝ) * α₁ * F + a' * F by positivity)
  have hKD11 : 0 ≤ KDV1 T N δ α₁ β 1 1 := by
    have hC0 : 0 ≤ SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β :=
      C2nd_nonneg T hδ.le (by unfold Csc; positivity) (by positivity) hα0 hβ0 hβ1' 1
    have hNW : 0 ≤ NW T := by unfold NW; positivity
    unfold KDV1 Lw; positivity
  have hKD0 : 0 ≤ KD := by
    have hC0 : 0 ≤ SFBHyp.C2nd T N 1 δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ β :=
      C2nd_nonneg T hδ.le (by unfold Csc; positivity) (by positivity) hα0 hβ0 hβ1' 1
    have hNW : 0 ≤ NW T := by unfold NW; positivity
    rw [hKDdef]; unfold KDV1 Lw; positivity
  -- the bound times `a_{j(y)}`
  rw [le_mul_inv_iff₀ hA0]
  have e : (4 * (2 * m1 * (Real.sqrt N * (KD + 2 * (S.L : ℝ) * Real.exp (7 / 8 * δ * ((S.L : ℝ) + 4)) *
          Cg T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) α₁ * A * NSf T δ * (m1 * (2 * F)))) +
        m2 * (Real.sqrt N * (Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * A * NSf T δ * (2 * F) +
          Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) * NSf T δ *
            (m1 * (2 * F))))) +
      ((S.L : ℝ) ^ (2 * (S.toDomSeq).sc y))⁻¹ * (a * (Real.sqrt N * ((2 * Real.sqrt N) * ((2 * Real.sqrt N) *
        (Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * A * NSf T δ * (2 * F) +
          Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y) * NSf T δ *
            (m1 * (2 * F)))))))) * A =
      8 * Real.sqrt N * a * KD +
        32 * Real.sqrt N * S.L * Real.exp (7 / 8 * δ * ((S.L : ℝ) + 4)) * Cg T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) α₁ *
          NSf T δ * (a ^ 2 * F) +
        8 * Real.sqrt N * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * NSf T δ * (b2 * F) +
        8 * Real.sqrt N * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * NSf T δ * (b2 * a * F) +
        8 * Real.sqrt N * Real.sqrt N * Real.sqrt N * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * NSf T δ *
          (a * F + a ^ 2 * F) := by
    rw [ha, hb2, hA, pow_mul]
    field_simp
    ring
  rw [e]
  unfold KEu
  have hFH : 0 ≤ F + Hl := by positivity
  have t1 : KD ≤ KDV1 T N δ α₁ β 1 1 * (1 + 12 * S.L * α₁ + Km1 S C1) * (F + Hl) := by
    refine hKD.trans ?_
    have : a' * F ≤ Km1 S C1 * F := mul_le_mul_of_nonneg_right hK1y' hF
    have h12 : 0 ≤ 12 * (S.L : ℝ) * α₁ := by positivity
    have hX : F + (Hl + 12 * (S.L : ℝ) * α₁ * F + a' * F) ≤ (1 + 12 * S.L * α₁ + Km1 S C1) * (F + Hl) := by
      linarith only [this, mul_nonneg h12 hHl0, mul_nonneg hK10 hHl0]
    calc KDV1 T N δ α₁ β 1 1 * (F + (Hl + 12 * (S.L : ℝ) * α₁ * F + a' * F))
        ≤ KDV1 T N δ α₁ β 1 1 * ((1 + 12 * S.L * α₁ + Km1 S C1) * (F + Hl)) := mul_le_mul_of_nonneg_left hX hKD11
      _ = _ := by ring
  have taKD : a * KD ≤ Km1 S C1 * (KDV1 T N δ α₁ β 1 1 * (1 + 12 * S.L * α₁ + Km1 S C1) * (F + Hl)) :=
    mul_le_mul hK1y t1 hKD0 hK10
  have taF : a * F ≤ Km1 S C1 * (F + Hl) :=
    (mul_le_mul_of_nonneg_right hK1y hF).trans (mul_le_mul_of_nonneg_left (by linarith) hK10)
  have ta2F : a ^ 2 * F ≤ Km1 S C1 ^ 2 * (F + Hl) := by
    have : a ^ 2 ≤ Km1 S C1 ^ 2 := pow_le_pow_left₀ ha0 hK1y 2
    exact (mul_le_mul_of_nonneg_right this hF).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have tbF : b2 * F ≤ Km2 S C1 C2 * (F + Hl) :=
    (mul_le_mul_of_nonneg_right hK2y hF).trans (mul_le_mul_of_nonneg_left (by linarith) hK20)
  have tbaF : b2 * a * F ≤ Km2 S C1 C2 * Km1 S C1 * (F + Hl) := by
    have : b2 * a ≤ Km2 S C1 C2 * Km1 S C1 := mul_le_mul hK2y hK1y ha0 hK20
    exact (mul_le_mul_of_nonneg_right this hF).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have c0 : 0 ≤ 8 * Real.sqrt N := by positivity
  have c1 : 0 ≤ 32 * Real.sqrt N * S.L * Real.exp (7 / 8 * δ * ((S.L : ℝ) + 4)) *
      Cg T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) α₁ * NSf T δ := by have := hcn.2; positivity
  have c2 : 0 ≤ 8 * Real.sqrt N * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * NSf T δ := by
    have := hcn.1; positivity
  have c3 : 0 ≤ 8 * Real.sqrt N * Real.sqrt N * Real.sqrt N * Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) * NSf T δ := by
    have := hcn.1; positivity
  have u0 := mul_le_mul_of_nonneg_left taKD c0
  have u1 := mul_le_mul_of_nonneg_left ta2F c1
  have u2 := mul_le_mul_of_nonneg_left tbF c2
  have u3 := mul_le_mul_of_nonneg_left tbaF c2
  have u4 := mul_le_mul_of_nonneg_left (add_le_add taF ta2F) c3
  linarith only [u0, u1, u2, u3, u4]

end WalkLocal
end CoreLean

end
