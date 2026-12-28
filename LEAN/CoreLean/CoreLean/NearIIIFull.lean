module

public import CoreLean.CubeHoloReal
public import CoreLean.NearDataDiff
public import CoreLean.NearIII
public import CoreLean.NearHolo

@[expose] public section

/-! # `prop:near-pairs`, `eq:near-plaquettes`

The bounds `eq:near-plaquettes` of the plaquettes and the current of `e^{ia₀𝓗(B'')}`, `B'' = τB(𝐀) + B'`, on `□^{∼2}`,
with the constants explicit: for a representative `(q, U, A')` of the cube of the radii `(α*₀, α*₁)` with the gauge of
a cube chart `c₀`, `‖𝔥‖_{∞,*}, a_{n+1}‖𝔥‖_{∞,□^{∼4}} ⩽ β`, the factor `w = w_rw_c` of the gauge with `‖w_c − id‖ ⩽ ε'`,
`a_n‖𝐀‖_∞ ⩽ α₂` and `‖B'‖_∞ ⩽ α₃`, all small, the plaquettes are at most
`((1 + C₆β)⁶(1 + ε')(1 − ε')^{−1}α*₀(a_j/a_{n+1})² + C_P((a_j/a_{n+1})²β² + Lα₂ + α₃))(a₀/a_j)²` and `a_j³` times the
current at most the same number. The proof combines:
* `cube_h_rep` (the data `B''(q)` of the cube chart, `‖B''(q)‖ ⩽ C_BMα*₀`) and `near_P1` (step 6 and the derived
  configuration of the representative), through `B(0) = B_j` (`nearB_zero_eq_nearBj`, `a₀‖𝔥‖ ⩽ β < 1/4`);
* `near_sigma` (`S₀ = 8c₁·11K_σL(a_j/a_{n+1})β`), `nearB_bound` (`‖B(𝐀)‖ ⩽ K_BL(9α₂ + β)`), `nearB_diff`
  (`‖B(𝐀) − B(0)‖ ⩽ K_DLα₂`);
* `near_iii_bounds` (steps 7 and 8), with `c₁ = c₁(½, δ/2)` a function of `L` and `δ` (`near_c1_eq`).
It also records the holomorphy of `𝔥(A')` (`cube_point_analytic`) and of `(𝔥, 𝐀) ↦ B(𝐀)` (`nearB_pair_analyticAt`) at
the point, for step 10.
* `near_c1_eq`, `near_iii_full`. -/

open Set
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

/-- **`c₁(½, δ/2)` of `𝖲_j`** is `2²¹L⁸e^{δ/2}(δ/4)^{−4}`. -/
theorem near_c1_eq {hG : G.LieInput} (S : SeqDom) (Q : PairSetting hG S) (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    {j : ℕ} (hj : j ≤ S.k) :
    ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) =
      2 ^ 21 * (S.L : ℝ) ^ 8 * Real.exp (2 * (1 / 2 * (Q.P.δ / 2))) * (1 / 2 * (Q.P.δ / 2))⁻¹ ^ 4 := rfl

/-- `(a/a_{n+1})² = (a_j/a_{n+1})²(a/a_j)²`. -/
theorem ratio_sq_split {a aj an : ℝ} (haj : aj ≠ 0) : (a / an) ^ 2 = (aj / an) ^ 2 * (a / aj) ^ 2 := by
  rw [← mul_pow]; congr 1; field_simp

open Classical in
/-- **`eq:near-plaquettes`, with the constants explicit** (see the module documentation). -/
theorem near_iii_full (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ κ Kb CP C₆ : ℝ, 0 < κ ∧ 0 ≤ Kb ∧ 0 ≤ CP ∧ 0 ≤ C₆ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (c₀ : CubeChart Q n hn k) {j : ℕ} (hj : j ≤ S.k),
      1 ≤ j → j ≤ n →
    ∀ (c : NearChart S Q n k j hj) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
      (J A' : XBonds S (cube0 S n k) → Mat) {α₀s α₁s β ε' α₂ α₃ : ℝ},
      0 < α₀s → 0 ≤ α₁s → 0 < β → 0 ≤ ε' → ε' ≤ 1 / 2 → 0 < α₂ → 0 ≤ α₃ →
      (S.L : ℝ) ^ S.mM * (α₀s + α₁s) ≤ κ → (S.L : ℝ) * β ≤ κ → (S.L : ℝ) * α₂ ≤ κ → α₃ ≤ κ →
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀s α₁s (cubeMkPair n k A' U J) U A' →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (cubeDerived Q n hn k (cubeMkPair n k A' U J) U).gauge (c₀.w (cubeMkPair n k A' U J) U) μ x =
          expU ((Complex.I * aC S) • c₀.h (cubeMkPair n k A' U J) μ x)) →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) (c₀.h (cubeMkPair n k A' U J)) ≤ β →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) (c₀.h (cubeMkPair n k A' U J)) ≤ β →
    ∀ (wr wc : Site (SequenceAverages.N0 S) → GLN), (∀ x, wr x ∈ G.carrier) →
      (∀ x ∈ fineSet S (cube0 S n k), c₀.w (cubeMkPair n k A' U J) U x = wr x * wc x ∧
        ‖((wc x : GLN) : Mat) - 1‖ ≤ ε') →
    ∀ (A : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) →
      sp S.L S.k n * sup1On S (cube0 S n k) A ≤ α₂ →
    ∀ (B' : LBond (nearT S Q n k j hj) → Mat), (∀ cb, B' cb ∈ G.lieC) → ‖B'‖ ≤ α₃ →
    ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      ‖(τ : ℂ) • nearB Q n k j hj (c₀.h (cubeMkPair n k A' U J)) A + B'‖ ≤
        Kb * ((S.L : ℝ) * β + (S.L : ℝ) * α₂ + α₃) ∧
      ‖(τ : ℂ) • nearB Q n k j hj (c₀.h (cubeMkPair n k A' U J)) A + B'‖ < Q.P.C_d * cubeEps S Q ∧
      (∀ cb, ((τ : ℂ) • nearB Q n k j hj (c₀.h (cubeMkPair n k A' U J)) A + B') cb ∈ G.lieC) ∧
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (cube2 S n k)) μ ν x →
        hs ((plaq (nearE (S := S) c ((τ : ℂ) • nearB Q n k j hj (c₀.h (cubeMkPair n k A' U J)) A + B')) μ ν x :
          Mat) - 1) ≤
          ((1 + C₆ * β) ^ 3 * (1 + C₆ * β) ^ 3 * ((1 + ε') * (1 - ε')⁻¹) * α₀s *
              (sp S.L S.k j / sp S.L S.k (n + 1)) ^ 2 +
            CP * ((sp S.L S.k j / sp S.L S.k (n + 1)) ^ 2 * β ^ 2 + (S.L : ℝ) * α₂ + α₃)) *
          (a0 S / sp S.L S.k j) ^ 2) ∧
      (∀ μ x, SupportCont.Six (PlaqIn (fineSet S (cube2 S n k))) μ x →
        sp S.L S.k j ^ 3 * ‖current (aC S) hG
          (nearE (S := S) c ((τ : ℂ) • nearB Q n k j hj (c₀.h (cubeMkPair n k A' U J)) A + B')) μ x‖ ≤
          (1 + C₆ * β) ^ 3 * (1 + C₆ * β) ^ 3 * ((1 + ε') * (1 - ε')⁻¹) * α₀s *
              (sp S.L S.k j / sp S.L S.k (n + 1)) ^ 2 +
            CP * ((sp S.L S.k j / sp S.L S.k (n + 1)) ^ 2 * β ^ 2 + (S.L : ℝ) * α₂ + α₃)) ∧
      (∀ μ y, AnalyticAt ℂ (fun A'' : XBonds S (cube0 S n k) → Mat => c₀.h (cubeMkPair n k A'' U J) μ y) A') ∧
      AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        nearB Q n k j hj p.1 p.2) (c₀.h (cubeMkPair n k A' U J), A) := by
  classical
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hh₀ : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cB, KB, hcB, hKB, hBd⟩ := nearB_bound G hG hGc (hS R₀) hh₀
  obtain ⟨cσ, Kσ, hcσ, hKσ, hSg⟩ := near_sigma G hG hGc (hS R₀) hh₀
  obtain ⟨cD, KD, hcD, hKD, hDf⟩ := nearB_diff G hG hGc (hS R₀) hh₀
  obtain ⟨cA, hcA, hAn⟩ := nearB_pair_analyticAt G hG hGc (hS R₀) hh₀
  obtain ⟨c11, CB, hc11, hCB, hRep⟩ := cube_h_rep G hG hGc hN R₀ P₀ hP₀
  obtain ⟨r₆, cs₆, C₆, hr₆, hcs₆, hC₆, hP1⟩ := near_P1 G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (R₀.L : ℝ) := ⟨_, rfl⟩
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  have hδ := P₀.δ_pos
  obtain ⟨c1₀, hc1₀d⟩ : ∃ c : ℝ, c = 2 ^ 21 * L ^ 8 * Real.exp (2 * (1 / 2 * (P₀.δ / 2))) *
      (1 / 2 * (P₀.δ / 2))⁻¹ ^ 4 := ⟨_, rfl⟩
  have hc1₀ : 0 ≤ c1₀ := by rw [hc1₀d]; positivity
  have hB₆ := P₀.B₆_nonneg
  obtain ⟨Cdε, hCdεd⟩ : ∃ c : ℝ, c = P₀.C_d * (P₀.aV1' / P₀.C_d') := ⟨_, rfl⟩
  have hCdε : 0 < Cdε := by
    rw [hCdεd]; exact mul_pos (zero_lt_one.trans_le P₀.one_le_C_d) (div_pos P₀.aV1'_pos P₀.C_d'_pos)
  obtain ⟨Qm, hQmd⟩ : ∃ c : ℝ, c = 2 * P₀.B₆ / Cdε := ⟨_, rfl⟩
  have hQm : 0 ≤ Qm := by rw [hQmd]; positivity
  obtain ⟨CE, hCEd⟩ : ∃ c : ℝ, c = 10000 * N * (1 + P₀.B₆ + Qm) ^ 2 := ⟨_, rfl⟩
  have hCE : 0 ≤ CE := by rw [hCEd]; positivity
  obtain ⟨Aσ, hAσd⟩ : ∃ c : ℝ, c = 8 * c1₀ * (11 * (Kσ * L)) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by linarith only [hL1]
  have hAσ : 0 ≤ Aσ := by rw [hAσd]; positivity
  obtain ⟨CP, hCPd⟩ : ∃ c : ℝ, c = CE * (Aσ ^ 2 + 8 * c1₀ * (KD + 1)) := ⟨_, rfl⟩
  have hCP : 0 ≤ CP := by rw [hCPd]; positivity
  have hsqN : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact_mod_cast hN
  obtain ⟨W, hWd⟩ : ∃ c : ℝ, c = P₀.B₆ * Aσ + Qm * Aσ ^ 2 + 8 * P₀.B₆ * c1₀ * (KD + 1) + 8 * c1₀ * (KD + 1) + 1 :=
    ⟨_, rfl⟩
  have hW0 : 1 ≤ W := by
    rw [hWd]
    have : 0 ≤ P₀.B₆ * Aσ + Qm * Aσ ^ 2 + 8 * P₀.B₆ * c1₀ * (KD + 1) + 8 * c1₀ * (KD + 1) := by positivity
    linarith only [this]
  obtain ⟨κ, hκd⟩ : ∃ c : ℝ, c = min (min (min c11 (r₆ / (2 * (CB + 1)))) (min cs₆ (1 / 3200)))
    (min (min (min cσ cB) (min cD cA) / 10) (min (1 / (80 * (Kσ + KB + 1)))
      (min (Cdε / (40 * (KB + 1))) (min (1 / (Aσ + 1)) (1 / (48 * Real.sqrt N * W)))))) := ⟨_, rfl⟩
  have hκ : 0 < κ := by
    rw [hκd]
    refine lt_min (lt_min (lt_min hc11 (by positivity)) (lt_min hcs₆ (by norm_num)))
      (lt_min (div_pos (lt_min (lt_min hcσ hcB) (lt_min hcD hcA)) (by norm_num)) (lt_min (by positivity)
        (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have k11 : κ ≤ c11 := by
    rw [hκd]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have kr6 : κ ≤ r₆ / (2 * (CB + 1)) := by
    rw [hκd]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have kcs : κ ≤ cs₆ := by
    rw [hκd]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k32 : κ ≤ 1 / 3200 := by
    rw [hκd]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have kc10 : κ ≤ min (min cσ cB) (min cD cA) / 10 := by
    rw [hκd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have kK : κ ≤ 1 / (80 * (Kσ + KB + 1)) := by
    rw [hκd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have kCd : κ ≤ Cdε / (40 * (KB + 1)) := by
    rw [hκd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have kAσ : κ ≤ 1 / (Aσ + 1) := by
    rw [hκd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have kW : κ ≤ 1 / (48 * Real.sqrt N * W) := by
    rw [hκd]; exact (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have k10 : 10 * κ ≤ min (min cσ cB) (min cD cA) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)] at kc10; linarith only [kc10]
  have kσ : 10 * κ ≤ cσ := k10.trans ((min_le_left _ _).trans (min_le_left _ _))
  have kB : 10 * κ ≤ cB := k10.trans ((min_le_left _ _).trans (min_le_right _ _))
  have kD : 10 * κ ≤ cD := k10.trans ((min_le_right _ _).trans (min_le_left _ _))
  have kA : 10 * κ ≤ cA := k10.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκ1 : κ ≤ 1 := k32.trans (by norm_num)
  have hlog := log_two_gt_eighth
  have hKlog : (Kσ + KB + 1) * (10 * κ) ≤ 1 / 8 := by
    rw [le_div_iff₀ (by positivity)] at kK
    have e : (Kσ + KB + 1) * (10 * κ) = κ * (80 * (Kσ + KB + 1)) / 8 := by ring
    rw [e]; linarith only [kK]
  have hKBlog : KB * (10 * κ) < Real.log 2 := by
    have : KB * (10 * κ) ≤ (Kσ + KB + 1) * (10 * κ) := mul_le_mul_of_nonneg_right (by linarith only [hKσ]) (by positivity)
    linarith only [this, hKlog, hlog]
  have hKσlog : Kσ * (10 * κ) < Real.log 2 := by
    have : Kσ * (10 * κ) ≤ (Kσ + KB + 1) * (10 * κ) := mul_le_mul_of_nonneg_right (by linarith only [hKB]) (by positivity)
    linarith only [this, hKlog, hlog]
  have hKBCd : (KB + 1) * (10 * κ) ≤ Cdε / 4 := by
    rw [le_div_iff₀ (by positivity)] at kCd
    have e : (KB + 1) * (10 * κ) = κ * (40 * (KB + 1)) / 4 := by ring
    rw [e]; linarith only [kCd]
  have hWκ : W * κ ≤ 1 / (48 * Real.sqrt N) := by
    rw [le_div_iff₀ (by positivity)] at kW
    rw [le_div_iff₀ (by positivity)]; linarith only [kW]
  have hAσκ : Aσ * κ ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at kAσ
    nlinarith only [kAσ, hκ]
  refine ⟨κ, 9 * KB + 1, CP, C₆, hκ, by positivity, hCP, hC₆, ?_⟩
  intro S Q hSL hSame hϱ hM hTor n hn k c₀ j hj hj1 hjn c U J A' α₀s α₁s β ε' α₂ α₃ hα₀ hα₁ hβ hε0 hε1 hα₂ hα₃
    hMα hLβ hLα hα₃κ hrep hgauge hland hsup4 wr wc hwr hw A hAl hAs B' hB'l hB'n τ hτ0 hτ1
  -- the constants of `Q`
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, -, -, -⟩ := hP₀'
  have e_R₁ : Q.P.R₁ = P₀.R₁ := hSame.2.1
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have e_Cd : Q.P.C_d = P₀.C_d := hSame.2.2.2.2.2.2.1
  have e_Cd' : Q.P.C_d' = P₀.C_d' := hSame.2.2.2.2.2.2.2.1
  have e_aV1' : Q.P.aV1' = P₀.aV1' := hSame.2.2.2.2.2.2.2.2.2.1
  have e_B₆ : Q.P.B₆ = P₀.B₆ := hSame.2.2.2.2.2.2.2.2.2.2.2.1
  have e_δ : Q.P.δ = P₀.δ := hSame.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hL3 := R₀.three_le_L
  have hR₂2 : 2 ≤ Q.P.R₂ := by
    rw [e_R₂]; exact le_trans (by norm_num) (le_trans (Nat.le_add_left 6 _) hR₂)
  have hR₁₂ : 22 + 5 * Q.P.R₁ ≤ Q.P.R₂ := by
    rw [e_R₁, e_R₂]
    have h1 : 3 * (20 + 5 * P₀.R₁) ≤ R₀.L * (20 + 5 * P₀.R₁) := Nat.mul_le_mul_right _ hL3
    calc 22 + 5 * P₀.R₁ ≤ 3 * (20 + 5 * P₀.R₁) := by omega
      _ ≤ R₀.L * (20 + 5 * P₀.R₁) := h1
      _ ≤ P₀.R₂ := le_trans (Nat.le_add_right _ 6) hR₂
  have hSh : hS S = hS R₀ := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hSLr : (S.L : ℝ) = L := by rw [hLdef]; exact_mod_cast hSL
  obtain ⟨-, -, -, -, -, hmT, -⟩ := near_setting_facts R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
  have hCdQ : Q.P.C_d * cubeEps S Q = Cdε := by rw [hCdεd]; unfold cubeEps; rw [e_Cd, e_aV1', e_Cd']
  have hc1 : ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) = c1₀ := by
    rw [near_c1_eq, e_δ, hSLr, hc1₀d]
  have hL0' : (1 : ℝ) ≤ S.L := by rw [hSLr]; exact hL1
  have hβκ : β ≤ κ := (le_mul_of_one_le_left hβ.le hL0').trans hLβ
  have hα₂κ : α₂ ≤ κ := (le_mul_of_one_le_left hα₂.le hL0').trans hLα
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hs0 : 0 ≤ sp S.L S.k j / sp S.L S.k (n + 1) := div_nonneg hspj.le hspn.le
  have hs1 : sp S.L S.k j / sp S.L S.k (n + 1) ≤ 1 := (div_le_one hspn).2 (sp_mono (S := S) (by omega))
  -- the cube's representative and its chart data
  obtain ⟨-, -, hBl, -, hBn, hBs, hhl, -, hdef, hdat, hW⟩ :=
    hRep κ hκ k11 S Q hSL hSame hϱ hM hTor n hn k c₀ hα₀.le hα₁ hMα _ U A' hrep
  have hBr6 : ‖CubeChart.B Q n hn k (cubeMkPair n k A' U J)‖ < r₆ := by
    have hM0 : 0 ≤ (S.L : ℝ) ^ S.mM := by positivity
    have h1 : (S.L : ℝ) ^ S.mM * α₀s ≤ κ :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hα₁) hM0).trans hMα
    have h2 : CB * ((S.L : ℝ) ^ S.mM * α₀s) ≤ CB * κ := mul_le_mul_of_nonneg_left h1 hCB
    have h3 : CB * κ ≤ CB * (r₆ / (2 * (CB + 1))) := mul_le_mul_of_nonneg_left kr6 hCB
    have h4 : CB * (r₆ / (2 * (CB + 1))) < r₆ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith only [hr₆, hCB]
    linarith only [hBn, h2, h3, h4]
  -- step 6 and the derived configuration of the representative
  obtain ⟨hP1P, hP1J⟩ := hP1 S Q hSL hSame hϱ hM n hn k c₀ hj (by omega) c U J A' hrep hBr6 hBl hgauge β hβ
    (hβκ.trans kcs) hland wr wc ε' hε0 (by linarith only [hε1]) hwr hw
  -- `B(0) = B_j`
  set h := c₀.h (cubeMkPair n k A' U J) with hhd
  have ha0h : ∀ μ x, a0 S * ‖h μ x‖ ≤ β := fun μ x => by
    have h1 := vbs_le_landau (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1) h μ x
    have h2 := spacing_le_of_sc (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (j := 0) (x := x)
      (Nat.zero_le _)
    rw [pow_zero, mul_one] at h2
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans (h1.trans hland)
  have hlink : nearB Q n k j hj h 0 = nearBj c₀ j hj (CubeChart.B Q n hn k (cubeMkPair n k A' U J)) :=
    nearB_zero_eq_nearBj c₀ j hj _ (fun μ x _ => lt_of_le_of_lt (ha0h μ x) (by linarith only [hβκ, k32]))
  -- the data `B(0)` and `B(𝐀)`
  have hsup0 : sp S.L S.k n * sup1On S (cube0 S n k) (0 : Form1 N (SequenceAverages.N0 S)) ≤ β := by
    have h0 : sup1On S (cube0 S n k) (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
      (supOn_le_iff le_rfl).2 fun a _ => by simp
    have := Lattices.sp_pos (k := S.k) S.Lpos n
    nlinarith only [h0, this, hβ]
  have hL10β : (S.L : ℝ) * (9 * β + β) ≤ 10 * κ := by linarith only [hLβ]
  have hL9 : (S.L : ℝ) * (9 * α₂ + β) ≤ 10 * κ := by linarith only [hLβ, hLα]
  have h3200 : 32 * (9 * β + β) ≤ 1 := by linarith only [hβκ, k32]
  have h3200' : 32 * (9 * α₂ + β) ≤ 1 := by linarith only [hβκ, hα₂κ, k32]
  obtain ⟨-, hB0n, hB0l⟩ := hBd S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h 0 β β hβ.le hβ h3200
    (hL10β.trans kB) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hL10β hKB) hKBlog)
    (fun _ _ => (G.lieCSubmodule hG).zero_mem) hhl hland hsup0
  obtain ⟨hdefA, hBAn, hBAl⟩ := hBd S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h A β α₂ hβ.le hα₂ h3200'
    (hL9.trans kB) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hL9 hKB) hKBlog) hAl hhl hland hAs
  have hdiff := hDf S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h A β α₂ hβ.le hα₂
    (hLβ.trans (by linarith only [kD, hκ])) (hLα.trans (by linarith only [kD, hκ])) hAl hhl hland hAs
  -- the weighted sum of `B(0)`
  have hSig0 := hSg S Q hSh hR₂2 hM hϱ hmT n hn k j hj hj1 hjn h β hβ (by linarith only [hβκ, k32])
    (by linarith only [hLβ, kσ]) (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith only [hLβ]) hKσ)
      hKσlog) hhl hland hsup4
  -- the data `B''` and `B'' − τB(0)`
  have hτn : ‖(τ : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hτ0]; exact hτ1
  set B₀ := nearB Q n k j hj h 0 with hB₀d
  set BA := nearB Q n k j hj h A with hBAd
  have hΔeq : (τ : ℂ) • BA + B' - (τ : ℂ) • B₀ = (τ : ℂ) • (BA - B₀) + B' := by rw [smul_sub]; abel
  have hΔ : ‖(τ : ℂ) • BA + B' - (τ : ℂ) • B₀‖ ≤ KD * ((S.L : ℝ) * α₂) + α₃ := by
    rw [hΔeq]
    calc ‖(τ : ℂ) • (BA - B₀) + B'‖ ≤ ‖(τ : ℂ)‖ * ‖BA - B₀‖ + ‖B'‖ := by
          rw [← norm_smul]; exact norm_add_le _ _
      _ ≤ 1 * (KD * ((S.L : ℝ) * α₂)) + α₃ :=
          add_le_add (mul_le_mul hτn hdiff (norm_nonneg _) zero_le_one) hB'n
      _ = KD * ((S.L : ℝ) * α₂) + α₃ := by ring
  have hB2n : ‖(τ : ℂ) • BA + B'‖ ≤ KB * ((S.L : ℝ) * (9 * α₂ + β)) + α₃ :=
    calc ‖(τ : ℂ) • BA + B'‖ ≤ ‖(τ : ℂ)‖ * ‖BA‖ + ‖B'‖ := by rw [← norm_smul]; exact norm_add_le _ _
      _ ≤ 1 * (KB * ((S.L : ℝ) * (9 * α₂ + β))) + α₃ :=
          add_le_add (mul_le_mul hτn hBAn (norm_nonneg _) zero_le_one) hB'n
      _ = KB * ((S.L : ℝ) * (9 * α₂ + β)) + α₃ := by ring
  have hKBκ : KB * ((S.L : ℝ) * (9 * α₂ + β)) ≤ KB * (10 * κ) := mul_le_mul_of_nonneg_left hL9 hKB
  have hKB1 : KB * (10 * κ) + 10 * κ = (KB + 1) * (10 * κ) := by ring
  have hB2lt : ‖(τ : ℂ) • BA + B'‖ < Q.P.C_d * cubeEps S Q := by
    rw [hCdQ]
    linarith only [hB2n, hKBκ, hα₃κ, hKB1, hKBCd, hCdε, hκ]
  have hB0half : ‖B₀‖ ≤ Q.P.C_d * cubeEps S Q / 2 := by
    rw [hCdQ]
    have h1 : KB * ((S.L : ℝ) * (9 * β + β)) ≤ KB * (10 * κ) := mul_le_mul_of_nonneg_left hL10β hKB
    linarith only [hB0n, h1, hKB1, hKBCd, hCdε, hκ]
  have hB2l : ∀ cb, ((τ : ℂ) • BA + B') cb ∈ G.lieC := fun cb =>
    (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).smul_mem _ (hBAl cb)) (hB'l cb)
  -- the weighted sums `S₀ = A_σ(a_j/a_{n+1})β` and `S_D = 8c₁‖B'' − τB(0)‖`
  set s := sp S.L S.k j / sp S.L S.k (n + 1) with hsd
  have hS0e : 8 * ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) * (11 * (Kσ * (S.L : ℝ)) * (s * β)) =
      Aσ * (s * β) := by rw [hc1, hSLr, hAσd]; ring
  have hsβ : s * β ≤ κ := (mul_le_of_le_one_left hβ.le hs1).trans hβκ
  have hS0nn : 0 ≤ Aσ * (s * β) := by positivity
  have hS0κ : Aσ * (s * β) ≤ Aσ * κ := mul_le_mul_of_nonneg_left hsβ hAσ
  have hΔκ : ‖(τ : ℂ) • BA + B' - (τ : ℂ) • B₀‖ ≤ (KD + 1) * κ := by
    have h1 : KD * ((S.L : ℝ) * α₂) ≤ KD * κ := mul_le_mul_of_nonneg_left hLα hKD
    have e : (KD + 1) * κ = KD * κ + κ := by ring
    linarith only [hΔ, h1, hα₃κ, e]
  have hSDκ : 8 * c1₀ * ‖(τ : ℂ) • BA + B' - (τ : ℂ) • B₀‖ ≤ 8 * c1₀ * (KD + 1) * κ := by
    have := mul_le_mul_of_nonneg_left hΔκ (by positivity : (0 : ℝ) ≤ 8 * c1₀)
    linarith only [this]
  have hWκ' : (P₀.B₆ * Aσ + Qm * Aσ ^ 2 + 8 * P₀.B₆ * c1₀ * (KD + 1) + 8 * c1₀ * (KD + 1) + 1) * κ ≤
      1 / (48 * Real.sqrt N) := by rw [← hWd]; exact hWκ
  have h48 : 1 / (48 * Real.sqrt N) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith only [hsqN]
  have hSD1 : 8 * ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) *
      ‖(τ : ℂ) • BA + B' - (τ : ℂ) • B₀‖ ≤ 1 := by
    rw [hc1]
    have hp : 0 ≤ (P₀.B₆ * Aσ + Qm * Aσ ^ 2 + 8 * P₀.B₆ * c1₀ * (KD + 1)) * κ := by positivity
    have e : (P₀.B₆ * Aσ + Qm * Aσ ^ 2 + 8 * P₀.B₆ * c1₀ * (KD + 1) + 8 * c1₀ * (KD + 1) + 1) * κ =
        (P₀.B₆ * Aσ + Qm * Aσ ^ 2 + 8 * P₀.B₆ * c1₀ * (KD + 1)) * κ + 8 * c1₀ * (KD + 1) * κ + κ := by ring
    linarith only [hSDκ, hWκ', e, hp, h48, hκ]
  have hX : Q.P.B₆ * (8 * ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) *
        (11 * (Kσ * (S.L : ℝ)) * (s * β))) +
      2 * Q.P.B₆ / (Q.P.C_d * cubeEps S Q) * (8 * ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) *
        (11 * (Kσ * (S.L : ℝ)) * (s * β))) ^ 2 +
      Q.P.B₆ * (8 * ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) *
        ‖(τ : ℂ) • BA + B' - (τ : ℂ) • B₀‖) ≤ 1 / (48 * Real.sqrt N) := by
    rw [hS0e, e_B₆, hCdQ, ← hQmd, hc1]
    have h1 : P₀.B₆ * (Aσ * (s * β)) ≤ P₀.B₆ * Aσ * κ :=
      (mul_le_mul_of_nonneg_left hS0κ hB₆).trans_eq (mul_assoc _ _ _).symm
    have h2 : Qm * (Aσ * (s * β)) ^ 2 ≤ Qm * Aσ ^ 2 * κ := by
      have hsq : (Aσ * (s * β)) ^ 2 ≤ (Aσ * κ) ^ 2 := pow_le_pow_left₀ hS0nn hS0κ 2
      have hk2 : (Aσ * κ) ^ 2 ≤ Aσ ^ 2 * κ := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith only [hκ, hκ1]) (sq_nonneg _)
      exact (mul_le_mul_of_nonneg_left (hsq.trans hk2) hQm).trans_eq (mul_assoc _ _ _).symm
    have h3 : P₀.B₆ * (8 * c1₀ * ‖(τ : ℂ) • BA + B' - (τ : ℂ) • B₀‖) ≤ 8 * P₀.B₆ * c1₀ * (KD + 1) * κ := by
      have := mul_le_mul_of_nonneg_left hSDκ hB₆
      linarith only [this]
    have e : (P₀.B₆ * Aσ + Qm * Aσ ^ 2 + 8 * P₀.B₆ * c1₀ * (KD + 1) + 8 * c1₀ * (KD + 1) + 1) * κ =
        P₀.B₆ * Aσ * κ + Qm * Aσ ^ 2 * κ + 8 * P₀.B₆ * c1₀ * (KD + 1) * κ + (8 * c1₀ * (KD + 1) * κ + κ) := by ring
    have hp : 0 ≤ 8 * c1₀ * (KD + 1) * κ + κ := by positivity
    linarith only [h1, h2, h3, hWκ', e, hp]
  -- `e^{ia₀𝓗(B(0))}` in the units of `𝖲_j`
  set K₁ := (1 + C₆ * β) ^ 3 * (1 + C₆ * β) ^ 3 * ((1 + ε') * (1 - ε')⁻¹) with hK₁d
  have hK₁ : 0 ≤ K₁ := by
    have : 0 < 1 - ε' := by linarith only [hε1]
    positivity
  have hP1' : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (cube2 S n k)) μ ν x →
      hs ((plaq (nearE (S := S) c B₀) μ ν x : Mat) - 1) ≤ K₁ * α₀s * s ^ 2 * (a0 S / sp S.L S.k j) ^ 2 :=
    fun μ ν x hμν hP => by
      have h1 := hP1P μ ν x hμν hP
      rw [← hlink, ratio_sq_split (an := sp S.L S.k (n + 1)) hspj.ne'] at h1
      calc _ ≤ _ := h1
        _ = K₁ * α₀s * s ^ 2 * (a0 S / sp S.L S.k j) ^ 2 := by rw [hsd]; ring
  have hJ1' : ∀ μ x, SupportCont.Six (PlaqIn (fineSet S (cube2 S n k))) μ x →
      sp S.L S.k j ^ 3 * ‖current (aC S) hG (nearE (S := S) c B₀) μ x‖ ≤ K₁ * α₀s * s ^ 2 := fun μ x hx => by
    have h1 := hP1J μ x hx
    rw [← hlink] at h1
    have e : sp S.L S.k j ^ 3 * ‖current (aC S) hG (nearE (S := S) c B₀) μ x‖ =
        s ^ 3 * (sp S.L S.k (n + 1) ^ 3 * ‖current (aC S) hG (nearE (S := S) c B₀) μ x‖) := by
      rw [hsd]; field_simp
    rw [e]
    calc s ^ 3 * (sp S.L S.k (n + 1) ^ 3 * ‖current (aC S) hG (nearE (S := S) c B₀) μ x‖)
        ≤ s ^ 3 * (K₁ * α₀s) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ s ^ 2 * (K₁ * α₀s) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hs0 hs1 (by norm_num)) (by positivity)
      _ = K₁ * α₀s * s ^ 2 := by ring
  -- steps 7 and 8
  obtain ⟨hIP, hIJ⟩ := near_iii_bounds Q hM hR₁₂ hR₂2 hϱ hn k hjn c B₀ ((τ : ℂ) • BA + B') hB0l hB2l hB0half
    hB2lt.le hτ0 hτ1 (by rw [hS0e]; exact hS0nn) (by rw [hS0e]; linarith only [hS0κ, hAσκ]) hSD1 hX hSig0 hP1' hJ1'
  -- the error in the constants of `P₀`
  have hE : 10000 * N * (1 + Q.P.B₆ + 2 * Q.P.B₆ / (Q.P.C_d * cubeEps S Q)) ^ 2 *
      ((8 * ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) * (11 * (Kσ * (S.L : ℝ)) * (s * β))) ^ 2 +
        8 * ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) * ‖(τ : ℂ) • BA + B' - (τ : ℂ) • B₀‖) ≤
      CP * (s ^ 2 * β ^ 2 + (S.L : ℝ) * α₂ + α₃) := by
    rw [hS0e, e_B₆, hCdQ, ← hQmd, ← hCEd, hc1, hCPd]
    have hΔ' : 8 * c1₀ * ‖(τ : ℂ) • BA + B' - (τ : ℂ) • B₀‖ ≤ 8 * c1₀ * (KD + 1) * ((S.L : ℝ) * α₂ + α₃) := by
      have h1 : KD * ((S.L : ℝ) * α₂) + α₃ ≤ (KD + 1) * ((S.L : ℝ) * α₂ + α₃) := by
        have : 0 ≤ (S.L : ℝ) * α₂ := by positivity
        nlinarith only [this, hα₃, hKD]
      have := mul_le_mul_of_nonneg_left (hΔ.trans h1) (by positivity : (0 : ℝ) ≤ 8 * c1₀)
      linarith only [this]
    have hX0 : 0 ≤ s ^ 2 * β ^ 2 := by positivity
    have hY0 : 0 ≤ (S.L : ℝ) * α₂ + α₃ := by positivity
    have e1 : (Aσ * (s * β)) ^ 2 = Aσ ^ 2 * (s ^ 2 * β ^ 2) := by ring
    have h2 : Aσ ^ 2 * (s ^ 2 * β ^ 2) + 8 * c1₀ * (KD + 1) * ((S.L : ℝ) * α₂ + α₃) ≤
        (Aσ ^ 2 + 8 * c1₀ * (KD + 1)) * (s ^ 2 * β ^ 2 + (S.L : ℝ) * α₂ + α₃) := by
      have a1 : 0 ≤ Aσ ^ 2 * ((S.L : ℝ) * α₂ + α₃) := by positivity
      have a2 : 0 ≤ 8 * c1₀ * (KD + 1) * (s ^ 2 * β ^ 2) := by positivity
      have e2 : (Aσ ^ 2 + 8 * c1₀ * (KD + 1)) * (s ^ 2 * β ^ 2 + (S.L : ℝ) * α₂ + α₃) =
          Aσ ^ 2 * (s ^ 2 * β ^ 2) + Aσ ^ 2 * ((S.L : ℝ) * α₂ + α₃) + 8 * c1₀ * (KD + 1) * (s ^ 2 * β ^ 2) +
            8 * c1₀ * (KD + 1) * ((S.L : ℝ) * α₂ + α₃) := by ring
      linarith only [a1, a2, e2]
    rw [e1]
    exact (mul_le_mul_of_nonneg_left (by linarith only [h2, hΔ']) hCE).trans_eq (mul_assoc _ _ _).symm
  -- the outputs
  have hAbond : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ → sp S.L S.k n * ‖A μ x‖ ≤ α₂ := fun μ x hx => by
    have h1 : ‖A μ x‖ ≤ sup1On S (cube0 S n k) A :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube0 S n k)) q.1)
        (f := fun q => ‖A q.1 q.2‖) (a := (μ, x)) hx
    exact (mul_le_mul_of_nonneg_left h1 (Lattices.sp_pos (k := S.k) S.Lpos n).le).trans hAs
  refine ⟨?_, hB2lt, hB2l, fun μ ν x hμν hP => ?_, fun μ x hx => ?_,
    (cube_point_analytic c₀ U J A' hW hdef hdat hBs hBl).1,
    hAn S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h A β α₂ hβ.le hα₂ h3200' (hL9.trans kA) hAl hhl hland hAbond
      hdefA⟩
  · have e : KB * ((S.L : ℝ) * (9 * α₂ + β)) + α₃ = 9 * (KB * ((S.L : ℝ) * α₂)) + KB * ((S.L : ℝ) * β) + α₃ := by
      ring
    have e2 : (9 * KB + 1) * ((S.L : ℝ) * β + (S.L : ℝ) * α₂ + α₃) = 9 * (KB * ((S.L : ℝ) * β)) +
        9 * (KB * ((S.L : ℝ) * α₂)) + 9 * (KB * α₃) + (S.L : ℝ) * β + (S.L : ℝ) * α₂ + α₃ := by ring
    have a1 : 0 ≤ KB * ((S.L : ℝ) * β) := by positivity
    have a2 : 0 ≤ KB * α₃ := by positivity
    have a3 : 0 ≤ (S.L : ℝ) * β := by positivity
    have a4 : 0 ≤ (S.L : ℝ) * α₂ := by positivity
    rw [e2]
    linarith only [hB2n, e, a1, a2, a3, a4]
  · exact (hIP μ ν x hμν hP).trans (mul_le_mul_of_nonneg_right (by linarith only [hE]) (sq_nonneg _))
  · exact (hIJ μ x hx).trans (by linarith only [hE])

end RetainedSmallField
end CoreLean

end
