module

public import CoreLean.NearPairsProof
public import CoreLean.NearRemainderStatement
public import CoreLean.NearRemainder
public import CoreLean.SS6c

@[expose] public section

/-! # `prop:near-remainder`: the proof

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:near-remainder`: "For `τ ∈ [0, 1]` and a complex number `σ` with
`|σ| ⩽ r = α₃/‖B‖_∞` the function `B' = σB` satisfies `‖B'‖_∞ ⩽ α₃`, so that by Proposition `prop:near-pairs` the pair of
`W_j(τB + σB)` belongs to `𝔘^c_j(X; α₀, α₁)` and depends holomorphically on `σ`. Hence `σ ↦ f(τ + σ)` is holomorphic on
a neighbourhood of the closed disc of radius `r` and bounded there by `E₀e^{−κd_j(X)}`. … Cauchy's estimate … The last
statement is the chain rule for the composition of `τ ↦ τB` with the function of `B''`."

* `near_pair_coords_analyticAt`: the coordinates of the pair of `e^{ia₀𝓗(V(w))}` are holomorphic in `w` for `V`
  holomorphic, at a point of the polydisc of the chart with values in `𝔤^c`.
* `near_pair_manifold`: this pair lies on the manifold of pairs `(G^c)^𝖻 × (𝔤^c)^𝖻`.
* `holo_pairs_analyticAt`: a function holomorphic on pairs (`HolomorphicOnPairs`) is holomorphic along a holomorphic
  family of pairs of the manifold.
* `near_remainder`: `prop:near-remainder` for every `C₁₇`, with the `b` of `near_pairs` and `C₁₈` enlarged so that `B(𝐀)`
  has its values in `𝔤^c` (`nearB_bound`); the Taylor formula and the bound are `NearRemainder.near_taylor`, and the
  chain rule is `ContinuousLinearMap.iteratedFDerivWithin_comp_right` for `σ ↦ σB`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  StepCubes Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

omit [NeZero N] in
/-- The coordinates of the restriction of `(U, J)` to `X`. -/
theorem pairCoords_restrictPair (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S)) :
    pairCoords S (restrictPair S X V J) =
      ((fun b : XBonds S X => ((V b.val.1 b.val.2 : Matˣ) : Mat)), (fun b : XBonds S X => J b.val.1 b.val.2)) :=
  rfl

/-- **The coordinates of the pair of `e^{ia₀𝓗(V(w))}` on `X` are holomorphic in `w`.** -/
theorem near_pair_coords_analyticAt {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ}
    {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj) (X : Set (Tor (ellT S.L S.mT)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : E → LBond (nearT S Q n k j hj) → Mat) (w₀ : E)
    (hV : AnalyticAt ℂ V w₀) (hR : ‖V w₀‖ < Q.P.C_d * cubeEps S Q) (hl : ∀ cb, V w₀ cb ∈ G.lieC) :
    AnalyticAt ℂ (fun w => pairCoords S (restrictPair S X (nearE (S := S) c (V w))
      (current (aC S) hG (nearE (S := S) c (V w))))) w₀ := by
  obtain ⟨-, -, hAll⟩ := c.move
  have hH := (hAll _ hR hl).1
  have hHc : AnalyticAt ℂ (fun w => nearH c (V w)) w₀ :=
    AnalyticAt.comp (g := nearH c) (f := V) hH hV
  have hent : ∀ μ x, AnalyticAt ℂ (fun w => ((nearE (S := S) c (V w) μ x : Matˣ) : Mat)) w₀ := fun μ x => by
    have e : (fun w => ((nearE (S := S) c (V w) μ x : Matˣ) : Mat)) =
        fun w => NormedSpace.exp ((Complex.I * aC S) • nearH c (V w) μ x) := by
      funext w
      rw [nearE_apply]
      rfl
    rw [e]
    have hc := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hHc μ) x
    exact (NormedSpace.exp_analytic _).comp (hc.fun_const_smul (c := Complex.I * aC S))
  have hcur : ∀ μ x, AnalyticAt ℂ (fun w => current (aC S) hG (nearE (S := S) c (V w)) μ x) w₀ :=
    fun μ x => current_family_analyticAt (aC S) hG _ (fun μ' x' => hent μ' x') μ x
  rw [show (fun w => pairCoords S (restrictPair S X (nearE (S := S) c (V w))
      (current (aC S) hG (nearE (S := S) c (V w))))) = fun w =>
      ((fun b : XBonds S X => ((nearE (S := S) c (V w) b.val.1 b.val.2 : Matˣ) : Mat)),
        (fun b : XBonds S X => current (aC S) hG (nearE (S := S) c (V w)) b.val.1 b.val.2)) from
    funext fun w => pairCoords_restrictPair S X _ _]
  have h1 : AnalyticAt ℂ (fun w => fun b : XBonds S X => ((nearE (S := S) c (V w) b.val.1 b.val.2 : Matˣ) : Mat))
      w₀ := analyticAt_pi_iff.2 fun b => hent b.val.1 b.val.2
  have h2 : AnalyticAt ℂ (fun w => fun b : XBonds S X => current (aC S) hG (nearE (S := S) c (V w)) b.val.1 b.val.2)
      w₀ := analyticAt_pi_iff.2 fun b => hcur b.val.1 b.val.2
  exact AnalyticAt.prod (f := fun w => fun b : XBonds S X => ((nearE (S := S) c (V w) b.val.1 b.val.2 : Matˣ) : Mat))
    (g := fun w => fun b : XBonds S X => current (aC S) hG (nearE (S := S) c (V w)) b.val.1 b.val.2) h1 h2

/-- **The pair of `e^{ia₀𝓗(B'')}` lies on the manifold of pairs.** -/
theorem near_pair_manifold {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ}
    {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj) (X : Set (Tor (ellT S.L S.mT)))
    (B : LBond (nearT S Q n k j hj) → Mat) (hR : ‖B‖ < Q.P.C_d * cubeEps S Q) (hl : ∀ cb, B cb ∈ G.lieC) :
    restrictPair S X (nearE (S := S) c B) (current (aC S) hG (nearE (S := S) c B)) ∈ PairManifold S G X := by
  have hE := nearE_mem c B (nearH_mem c B hR hl)
  exact fun b => ⟨hE _ _, current_mem (aC S) hG hE _ _⟩

omit [NeZero N] in
/-- **A function holomorphic on pairs is holomorphic along a holomorphic family of pairs of the manifold.** -/
theorem holo_pairs_analyticAt {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} (fq : PairOn (N := N) S X → ℂ)
    (Oc : Set (PairCoords (N := N) S X))
    (hF : ∀ q ∈ PairManifold S G X, pairCoords S q ∈ Oc →
      ∃ F : PairCoords (N := N) S X → ℂ, AnalyticAt ℂ F (pairCoords S q) ∧
        ∀ᶠ y in 𝓝 (pairCoords S q), ∀ q' ∈ PairManifold S G X, pairCoords S q' = y → fq q' = F y)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : E → PairOn (N := N) S X) (w₀ : E)
    (hp : AnalyticAt ℂ (fun w => pairCoords S (p w)) w₀) (hm : ∀ᶠ w in 𝓝 w₀, p w ∈ PairManifold S G X)
    (hm₀ : p w₀ ∈ PairManifold S G X) (hO : pairCoords S (p w₀) ∈ Oc) :
    AnalyticAt ℂ (fun w => fq (p w)) w₀ := by
  obtain ⟨F, hFa, hev⟩ := hF _ hm₀ hO
  have hc : AnalyticAt ℂ (fun w => F (pairCoords S (p w))) w₀ :=
    AnalyticAt.comp (g := F) (f := fun w => pairCoords S (p w)) hFa hp
  have hev' := hp.continuousAt.eventually hev
  refine hc.congr ?_
  filter_upwards [hev', hm] with w h1 h2
  exact (h1 (p w) h2 rfl).symm

open Classical in
/-- **`prop:near-remainder`** (see the module documentation), for every number `C₁₇`. -/
theorem near_remainder (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (C₁₇ : ℝ) : NearRemainderStatement hG R₀ P₀ C₁₇ := by
  classical
  obtain ⟨b, C₁₈np, hb0, hb16, hCnp, hNP⟩ := near_pairs G hG hGc hconn R₀ P₀ hP₀ C₁₇
  have hh₀ : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cB, KB, hcB, hKB, hBd⟩ := nearB_bound G hG hGc (hS R₀) hh₀
  obtain ⟨C', hC'd⟩ : ∃ c : ℝ, c = |C₁₇| + 1 := ⟨_, rfl⟩
  have hC' : 1 ≤ C' := by rw [hC'd]; linarith only [abs_nonneg C₁₇]
  have hC17 : C₁₇ ≤ C' := by rw [hC'd]; linarith only [le_abs_self C₁₇]
  obtain ⟨L, hLd⟩ : ∃ l : ℝ, l = (R₀.L : ℝ) := ⟨_, rfl⟩
  have hL : 1 ≤ L := by rw [hLd]; exact_mod_cast R₀.Lpos
  obtain ⟨εB, hεBd⟩ : ∃ e : ℝ, e = min cB (min (1 / 320) (1 / (8 * (KB + 1)))) := ⟨_, rfl⟩
  have hεB : 0 < εB := by rw [hεBd]; exact lt_min hcB (lt_min (by norm_num) (by positivity))
  have kB : εB ≤ cB := by rw [hεBd]; exact min_le_left _ _
  have k320 : εB ≤ 1 / 320 := by rw [hεBd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have kK : εB ≤ 1 / (8 * (KB + 1)) := by rw [hεBd]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C₁₈, hC18d⟩ : ∃ c : ℝ, c = C₁₈np + 11 * C' * L / εB := ⟨_, rfl⟩
  have hD0 : 0 ≤ 11 * C' * L / εB := by
    have : 0 ≤ C' := by linarith only [hC']
    have : 0 ≤ L := by linarith only [hL]
    positivity
  have hle : C₁₈np ≤ C₁₈ := by rw [hC18d]; linarith only [hD0]
  have hDle : 11 * C' * L / εB ≤ C₁₈ := by rw [hC18d]; linarith only [hCnp]
  refine ⟨b, C₁₈, hb0, hb16, by linarith only [hCnp, hle], ?_⟩
  intro S Q hSL hSame hϱ hM hTor n hn j hj1 hjn α₀ α₁ α₀' α₁' α₂ α₃ hα₀ hα₁ hα₀' hα₁' hα₂ hα₃ c1 c2 c3 c4 c5
    k xb g hgb c₀ hgc hj c U J A' hrep A hAl hA2 hAg hAh E₀ κ T X hXl hX z hz F B f
  have hM0 : 0 < (S.L : ℝ) ^ S.mM := by have := S.Lpos; positivity
  -- the conditions at `C₁₈` of `near_pairs`
  have c1' : C₁₈np * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')) ≤ b :=
    (mul_le_mul_of_nonneg_right hle (by positivity)).trans c1
  have c2' : C₁₈np * (((S.L : ℝ) ^ S.mM) ^ 2 * α₀') ≤ b :=
    (mul_le_mul_of_nonneg_right hle (by positivity)).trans c2
  have c3' : C₁₈np * α₁ ≤ b := (mul_le_mul_of_nonneg_right hle hα₁.le).trans c3
  have c4' : C₁₈np * ((S.L : ℝ) ^ S.mM * α₀' + α₂ + α₃) ≤ α₁ :=
    (mul_le_mul_of_nonneg_right hle (by positivity)).trans c4
  have c5' : (1 + 8 * b) * (sp S.L S.k j / sp S.L S.k (n + 1)) ^ 2 * α₀' + C₁₈np * (α₂ + α₃) ≤ α₀ :=
    le_trans (add_le_add_right (mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ α₂ + α₃)) _) c5
  have hNP' := hNP S Q hSL hSame hϱ hM hTor n hn j hj1 hjn hα₀ hα₁ hα₀' hα₁' hα₂ hα₃ c1' c2' c3' c4' c5' k g hgb c₀
    hgc hj c U J A' hrep A hAl hA2 hAg hAh
  -- `B = B(𝐀)` has its values in `𝔤^c` (`nearB_bound`)
  have hBl : ∀ cb, B cb ∈ G.lieC := by
    have hP₀' := hP₀
    obtain ⟨-, -, hR₂, -, -, -, -⟩ := hP₀'
    have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
    have hR₂2 : 2 ≤ Q.P.R₂ := by
      rw [e_R₂]; exact le_trans (by norm_num) (le_trans (Nat.le_add_left 6 _) hR₂)
    have hSh : hS S = hS R₀ := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
    obtain ⟨-, -, -, -, -, hmT, -⟩ := near_setting_facts R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
    obtain ⟨-, -, hgl, -⟩ := hgb _ U A' hrep
    have hSLr : (S.L : ℝ) = L := by rw [hLd]; exact_mod_cast hSL
    -- `L(9α₂ + β) ⩽ ε_B` with `β = C'M(1 + 2b)α'₀`
    have hb98 : 1 + 2 * b ≤ 9 / 8 := by linarith only [hb16]
    have hC18_1 : 1 ≤ C₁₈ := by
      have h1 : (1 : ℝ) ≤ 11 * C' * L := by nlinarith only [hC', hL]
      have h2 : 11 * C' * L ≤ 11 * C' * L / εB := by
        rw [le_div_iff₀ hεB]; nlinarith only [h1, k320, hεB]
      linarith only [h1, h2, hDle]
    have hα₁16 : α₁ ≤ 1 / 16 := (le_mul_of_one_le_left hα₁.le hC18_1).trans (c3.trans hb16)
    have hY : C₁₈ * ((S.L : ℝ) ^ S.mM * α₀' + α₂) ≤ 1 / 16 := by
      have : C₁₈ * ((S.L : ℝ) ^ S.mM * α₀' + α₂) ≤ C₁₈ * ((S.L : ℝ) ^ S.mM * α₀' + α₂ + α₃) :=
        mul_le_mul_of_nonneg_left (by linarith only [hα₃]) (by linarith only [hC18_1])
      linarith only [this, c4, hα₁16]
    have hT : 11 * C' * L ≤ εB * C₁₈ := by
      have := hDle; rw [div_le_iff₀ hεB] at this; linarith only [this]
    have hsmall := small_mul_le hεB hT (by positivity) hY
    set β := C' * (S.L : ℝ) ^ S.mM * ((1 + 2 * b) * α₀') with hβd
    have hβ : (S.L : ℝ) * (9 * α₂ + β) ≤ εB := by
      have h1 : β ≤ (9 / 8) * C' * ((S.L : ℝ) ^ S.mM * α₀') := by
        rw [hβd]
        have : C' * (S.L : ℝ) ^ S.mM * ((1 + 2 * b) * α₀') = C' * ((S.L : ℝ) ^ S.mM * α₀') * (1 + 2 * b) := by ring
        rw [this]
        have hp : 0 ≤ C' * ((S.L : ℝ) ^ S.mM * α₀') := by positivity
        nlinarith only [hp, hb98]
      have h2 : (S.L : ℝ) * (9 * α₂ + β) ≤ 11 * C' * L * ((S.L : ℝ) ^ S.mM * α₀' + α₂) := by
        have hp1 : 0 ≤ (S.L : ℝ) ^ S.mM * α₀' := by positivity
        have a1 : 9 * α₂ ≤ 11 * C' * α₂ := by nlinarith only [hC', hα₂]
        have a2 : (9 / 8) * C' * ((S.L : ℝ) ^ S.mM * α₀') ≤ 11 * C' * ((S.L : ℝ) ^ S.mM * α₀') := by
          nlinarith only [hC', hp1]
        have a3 : 9 * α₂ + β ≤ 11 * C' * ((S.L : ℝ) ^ S.mM * α₀' + α₂) := by
          have e : 11 * C' * ((S.L : ℝ) ^ S.mM * α₀' + α₂) = 11 * C' * ((S.L : ℝ) ^ S.mM * α₀') + 11 * C' * α₂ := by
            ring
          linarith only [h1, a1, a2, e]
        have hS0 : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
        calc (S.L : ℝ) * (9 * α₂ + β) ≤ (S.L : ℝ) * (11 * C' * ((S.L : ℝ) ^ S.mM * α₀' + α₂)) :=
              mul_le_mul_of_nonneg_left a3 hS0
          _ = 11 * C' * (S.L : ℝ) * ((S.L : ℝ) ^ S.mM * α₀' + α₂) := by ring
          _ = 11 * C' * L * ((S.L : ℝ) ^ S.mM * α₀' + α₂) := by rw [← hSLr]
      linarith only [h2, hsmall]
    have hland : landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) (g.h (cubeMkPair n k A' U J) U A') ≤ β :=
      hgl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC17 hM0.le) (by positivity))
    have hβ0 : 0 ≤ β := by rw [hβd]; have : 0 ≤ C' := by linarith only [hC']
                           positivity
    have hLp : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    have h32 : 32 * (9 * α₂ + β) ≤ 1 := by
      have : 9 * α₂ + β ≤ (S.L : ℝ) * (9 * α₂ + β) :=
        le_mul_of_one_le_left (by positivity) (by exact_mod_cast S.Lpos)
      linarith only [this, hβ, k320]
    have hlog : KB * ((S.L : ℝ) * (9 * α₂ + β)) < Real.log 2 := by
      have h1 : KB * ((S.L : ℝ) * (9 * α₂ + β)) ≤ KB * εB := mul_le_mul_of_nonneg_left hβ hKB
      have h2 : KB * εB ≤ 1 / 8 := by
        rw [le_div_iff₀ (by positivity)] at kK
        nlinarith only [kK, hKB, hεB]
      linarith only [h1, h2, log_two_gt_eighth]
    exact (hBd S Q hSh hR₂2 hM hϱ hmT n hn k j hj (by omega) _ A β α₂ hβ0 hα₂ h32 (hβ.trans kB) hlog hAl
      (g.lie _ U A' hrep) hland hA2).2.2
  -- the definitions of `F`, `B`, `f`
  have hBdef : B = nearB Q n k j hj (g.h (cubeMkPair n k A' U J) U A') A := rfl
  have hfdef : ∀ σ : ℂ, f σ = T.E X (restrictPair S X (nearE (S := S) c (σ • B))
      (current (aC S) hG (nearE (S := S) c (σ • B)))) z := fun σ => rfl
  have hFdef : ∀ V : LBond (nearT S Q n k j hj) → G.lieCSubmodule hG, F V =
      T.E X (restrictPair S X (nearE (S := S) c (fun cb => (V cb : Mat)))
        (current (aC S) hG (nearE (S := S) c (fun cb => (V cb : Mat))))) z := fun V => rfl
  clear_value f F B
  rw [← hBdef] at hNP'
  have hσl : ∀ σ : ℂ, ∀ cb, (σ • B) cb ∈ G.lieC := fun σ cb => (G.lieCSubmodule hG).smul_mem σ (hBl cb)
  -- the pairs of `W_j(σB)` for `σ` near `[0, 1]`: `prop:near-pairs` at `τ` and `B' = (σ − τ)B`
  have hin : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ∀ σ : ℂ, ‖(σ - τ) • B‖ ≤ α₃ →
      restrictPair S X (nearE (S := S) c (σ • B)) (current (aC S) hG (nearE (S := S) c (σ • B))) ∈
        pairSpace₂ Q j X α₀ α₁ ∧ ‖σ • B‖ < Q.P.C_d * cubeEps S Q := by
    intro τ h0 h1 σ hσ
    obtain ⟨hpd, hsp, -⟩ := hNP' ((σ - τ) • B) (hσl _) hσ τ h0 h1
    have e : (τ : ℂ) • B + (σ - τ) • B = σ • B := by rw [← add_smul]; congr 1; ring
    rw [e] at hpd hsp
    exact ⟨hsp X hXl hX, hpd⟩
  obtain ⟨Oc, hOc, hOcD, hOcF⟩ := T.holo X hXl z hz
  -- `f` is holomorphic on the open set `O`
  have hpa : ∀ σ₀ : ℂ, ‖σ₀ • B‖ < Q.P.C_d * cubeEps S Q → AnalyticAt ℂ (fun σ : ℂ => pairCoords S
      (restrictPair S X (nearE (S := S) c (σ • B)) (current (aC S) hG (nearE (S := S) c (σ • B))))) σ₀ :=
    fun σ₀ h => near_pair_coords_analyticAt c X (fun σ : ℂ => σ • B) σ₀ (analyticAt_id.smul analyticAt_const) h
      (hσl σ₀)
  have hV0open : IsOpen {σ : ℂ | ‖σ • B‖ < Q.P.C_d * cubeEps S Q} :=
    isOpen_lt (continuous_id.smul continuous_const).norm continuous_const
  obtain ⟨O, hOd⟩ : ∃ O : Set ℂ, O = {σ : ℂ | ‖σ • B‖ < Q.P.C_d * cubeEps S Q} ∩ (fun σ : ℂ => pairCoords S
      (restrictPair S X (nearE (S := S) c (σ • B)) (current (aC S) hG (nearE (S := S) c (σ • B))))) ⁻¹' Oc :=
    ⟨_, rfl⟩
  have hOopen : IsOpen O := by
    rw [hOd]
    exact ContinuousOn.isOpen_inter_preimage (fun σ hσ => (hpa σ hσ).continuousAt.continuousWithinAt) hV0open hOc
  have hfa : ∀ σ₀ ∈ O, AnalyticAt ℂ f σ₀ := fun σ₀ h => by
    rw [hOd] at h
    have h1 := holo_pairs_analyticAt (fun q => T.E X q z) Oc hOcF (fun σ : ℂ => restrictPair S X
      (nearE (S := S) c (σ • B)) (current (aC S) hG (nearE (S := S) c (σ • B)))) σ₀ (hpa σ₀ h.1)
      (by
        filter_upwards [hV0open.mem_nhds h.1] with σ hσ
        exact near_pair_manifold c X _ hσ (hσl σ))
      (near_pair_manifold c X _ h.1 (hσl σ₀)) h.2
    exact h1.congr (Filter.Eventually.of_forall fun σ => (hfdef σ).symm)
  have hfd : DifferentiableOn ℂ f O := fun σ h => (hfa σ h).differentiableAt.differentiableWithinAt
  have hdisc : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → ∀ σ : ℂ, ‖(σ - τ) • B‖ ≤ α₃ →
      σ ∈ O ∧ ‖f σ‖ ≤ E₀ * Real.exp (-κ * linearSize S j X) := by
    intro τ h0 h1 σ hσ
    obtain ⟨hpd, hn⟩ := hin τ h0 h1 σ hσ
    refine ⟨by rw [hOd]; exact ⟨hn, hOcD _ hpd⟩, ?_⟩
    rw [hfdef]
    exact T.bound X hXl z hz _ hpd
  have hO01 : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → (τ : ℂ) ∈ O := fun τ h0 h1 =>
    (hdisc τ h0 h1 τ (by rw [sub_self, zero_smul, norm_zero]; exact hα₃.le)).1
  -- the chain rule
  have hchain : ∀ Bl : LBond (nearT S Q n k j hj) → G.lieCSubmodule hG, (∀ cb, (Bl cb : Mat) = B cb) →
      ∀ m : ℕ, iteratedDeriv m f 0 = iteratedFDeriv ℂ m F 0 (fun _ => Bl) := by
    intro Bl hBl' m
    let Lc : (LBond (nearT S Q n k j hj) → G.lieCSubmodule hG) →L[ℂ] (LBond (nearT S Q n k j hj) → Mat) :=
      ContinuousLinearMap.pi fun cb => (G.lieCSubmodule hG).subtypeL.comp (ContinuousLinearMap.proj cb)
    have hLc : ∀ v, Lc v = fun cb => (v cb : Mat) := fun v => rfl
    have hnorm : ∀ v, ‖Lc v‖ ≤ ‖v‖ := fun v => by
      rw [hLc]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun cb => ?_
      exact (le_of_eq rfl).trans (norm_le_pi_norm v cb)
    have hinF : ∀ v, ‖v‖ < α₃ →
        restrictPair S X (nearE (S := S) c (Lc v)) (current (aC S) hG (nearE (S := S) c (Lc v))) ∈
          pairSpace₂ Q j X α₀ α₁ ∧ ‖Lc v‖ < Q.P.C_d * cubeEps S Q := fun v hv => by
      obtain ⟨hpd, hsp, -⟩ := hNP' (Lc v) (fun cb => (v cb).2) ((hnorm v).trans hv.le) 0 le_rfl zero_le_one
      have e : ((0 : ℝ) : ℂ) • B + Lc v = Lc v := by rw [Complex.ofReal_zero, zero_smul, zero_add]
      rw [e] at hpd hsp
      exact ⟨hsp X hXl hX, hpd⟩
    have hFa : AnalyticOnNhd ℂ F (ball 0 α₃) := fun v hv => by
      rw [mem_ball_zero_iff] at hv
      have hpv := hinF v hv
      have hopen : IsOpen {w : LBond (nearT S Q n k j hj) → G.lieCSubmodule hG |
          ‖Lc w‖ < Q.P.C_d * cubeEps S Q} := isOpen_lt Lc.continuous.norm continuous_const
      have h1 := holo_pairs_analyticAt (fun q => T.E X q z) Oc hOcF (fun w => restrictPair S X
        (nearE (S := S) c (Lc w)) (current (aC S) hG (nearE (S := S) c (Lc w)))) v
        (near_pair_coords_analyticAt c X (fun w => Lc w) v (Lc.analyticAt v) hpv.2 (fun cb => (v cb).2))
        (by
          filter_upwards [hopen.mem_nhds hpv.2] with w hw
          exact near_pair_manifold c X _ hw (fun cb => (w cb).2))
        (near_pair_manifold c X _ hpv.2 (fun cb => (v cb).2)) (hOcD _ hpv.1)
      exact h1.congr (Filter.Eventually.of_forall fun w => (hFdef w).symm)
    let Ls : ℂ →L[ℂ] (LBond (nearT S Q n k j hj) → G.lieCSubmodule hG) :=
      (ContinuousLinearMap.id ℂ ℂ).smulRight Bl
    have hLs : ∀ σ : ℂ, Ls σ = σ • Bl := fun σ => rfl
    have hfF : f = F ∘ Ls := funext fun σ => by
      have e : (fun cb => ((Ls σ) cb : Mat)) = σ • B := funext fun cb => by
        rw [hLs, Pi.smul_apply, Submodule.coe_smul, hBl']
        rfl
      rw [Function.comp_apply, hfdef, hFdef, e]
    have hs : IsOpen (ball (0 : LBond (nearT S Q n k j hj) → G.lieCSubmodule hG) α₃) := isOpen_ball
    have hcd : ContDiffOn ℂ m F (ball 0 α₃) := hFa.contDiffOn hs.uniqueDiffOn
    have h0 : Ls 0 ∈ ball (0 : LBond (nearT S Q n k j hj) → G.lieCSubmodule hG) α₃ := by
      rw [map_zero]; exact mem_ball_self hα₃
    have hpre : IsOpen (Ls ⁻¹' ball 0 α₃) := hs.preimage Ls.continuous
    have key := Ls.iteratedFDerivWithin_comp_right hcd hs.uniqueDiffOn hpre.uniqueDiffOn h0 le_rfl
    rw [iteratedFDerivWithin_of_isOpen m hpre h0, iteratedFDerivWithin_of_isOpen m hs h0] at key
    rw [iteratedDeriv_eq_iteratedFDeriv, hfF, key, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      map_zero]
    congr 1
    funext i
    rw [hLs, one_smul]
  -- Taylor's formula and Cauchy's estimate
  by_cases hB0 : B = 0
  · have hall : ∀ σ : ℂ, ‖(σ - ((0 : ℝ) : ℂ)) • B‖ ≤ α₃ := fun σ => by
      rw [hB0, smul_zero, norm_zero]; exact hα₃.le
    obtain ⟨htay, -⟩ := NearRemainder.near_taylor hOopen hfd (r := 1) one_pos
      (fun τ _ σ _ => (hdisc 0 le_rfl zero_le_one σ (hall σ)).1)
      (fun τ _ σ _ => (hdisc 0 le_rfl zero_le_one σ (hall σ)).2)
    have hfc : f = fun _ => f 0 := funext fun σ => by rw [hfdef, hfdef, hB0, smul_zero, smul_zero]
    have h5 : ∀ τ : ℝ, iteratedDeriv 5 f τ = 0 := fun τ => by
      rw [hfc, iteratedDeriv_const]; rfl
    refine ⟨⟨O, hOopen, hO01, hfd⟩, htay, ?_, hchain⟩
    simp only [h5, smul_zero, intervalIntegral.integral_zero, norm_zero]
    rw [hB0, norm_zero, zero_div, zero_pow (by norm_num), mul_zero]
  · have hBpos : 0 < ‖B‖ := norm_pos_iff.2 hB0
    have hr : 0 < α₃ / ‖B‖ := div_pos hα₃ hBpos
    have hball : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ σ ∈ closedBall (τ : ℂ) (α₃ / ‖B‖), ‖(σ - τ) • B‖ ≤ α₃ :=
      fun τ _ σ hσ => by
        rw [mem_closedBall, dist_eq_norm] at hσ
        rw [norm_smul]
        calc ‖σ - τ‖ * ‖B‖ ≤ α₃ / ‖B‖ * ‖B‖ := mul_le_mul_of_nonneg_right hσ (norm_nonneg _)
          _ = α₃ := by field_simp
    obtain ⟨htay, hbd⟩ := NearRemainder.near_taylor hOopen hfd hr
      (fun τ hτ σ hσ => (hdisc τ hτ.1 hτ.2 σ (hball τ hτ σ hσ)).1)
      (fun τ hτ σ hσ => (hdisc τ hτ.1 hτ.2 σ (hball τ hτ σ hσ)).2)
    refine ⟨⟨O, hOopen, hO01, hfd⟩, htay, hbd.trans (le_of_eq ?_), hchain⟩
    rw [div_pow, div_pow, div_div_eq_mul_div, mul_div_assoc]

end RetainedSmallField
end CoreLean

end
