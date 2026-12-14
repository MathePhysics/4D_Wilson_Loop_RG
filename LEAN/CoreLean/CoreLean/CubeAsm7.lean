import CoreLean.CubeAsm6
import CoreLean.RetainedAdmissiblePairTransports

/-! # `lem:cube-terms`(v) at two representatives: the term of a box

BALABAN_CORE.tex (`959793639893`), `lem:cube-terms`(v): "Let `u` be a complex gauge transformation of the sites of `□₀`
such that `(𝐔^u, Ad_u𝐉)` is a representative of the same set … and such that `u(x_□) = e^{iμ}` with `μ ∈ 𝔤^c` and
`‖μ‖ ⩽ 1/8`. Then the numbers `𝖼^Z_𝖥`, `𝗇_𝖥`, and `N_{□,j}` formed with this representative and the field `Ad_u𝓗` are
those formed with `(𝐔, 𝐉)` and `𝓗`."

* `norm_AdRows_expU_le`: `‖Ad_{e^{iμ}}Y‖ ⩽ e^{2‖μ‖}‖Y‖` on data; `exp_quarter_lt_two`: `e^{1/4} < 2`.
* `cube_terms_v_box` (for a term): the number `𝖼^Z_𝖥` at the second representative `q^u` with `Ad_u𝓗` is that at `q`
  with `𝓗`. The gauge of the cube transforms as `Θ' = cΘu^{−1}` (`cube_theta_cov_C`), `𝔥' = Ad_c𝔥` (`CubeGauge.cov`),
  `c = u(x_□) = e^{iμ} ∈ G^c`; the fields become `Ad_c` of the old ones (`cubeAp_conj`, `cubeFieldA_conj`), and
  `boxInt_conj` applies with `𝖥` analytic on `‖B‖ < 2c₂₀𝗆` (`lem:box-function`(i)), real-invariant on
  `‖B‖ < min(r_I, c_I𝗆)` (`invReal_term`), the data along `t𝐀'` of norm `⩽ K₀(α + γ)` (`boxB_sizes`) and their
  conjugates of norm `< 2K₀(α + γ)`.
* `norm_AdRows_expU_le`, `exp_quarter_lt_two`, `cube_terms_v_box`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative
  RetainedNear

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- `‖Ad_{e^{iμ}}Y‖ ⩽ e^{2‖μ‖}‖Y‖` on data. -/
theorem norm_AdRows_expU_le {ι : Type*} [Fintype ι] (μ : Mat) (Y : ι → Mat) :
    ‖AdRowsCL (expU (Complex.I • μ)) Y‖ ≤ Real.exp (2 * ‖μ‖) * ‖Y‖ := by
  rw [AdRowsCL_apply]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  exact (RetainedAdmissiblePair.norm_Ad_exp_le μ (Y i)).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm Y i) (by positivity))

/-- `e^{1/4} < 2`. -/
theorem exp_quarter_lt_two : Real.exp (1 / 4) < 2 := by
  have h4 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  by_contra hge
  push Not at hge
  have : (2 : ℝ) ^ 4 ≤ Real.exp (1 / 4) ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
  rw [h4] at this
  norm_num at this
  linarith only [this, he]

open Classical in
/-- **`lem:cube-terms`(v) for `𝖼^Z_𝖥`, for a term** (see the module documentation). -/
theorem cube_terms_v_box (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb → 10 * S.L ^ S.mM < S.L ^ S.mT → 6 ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k), 1 ≤ n →
    ∀ (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k) {α₀' α₁' : ℝ}, 0 ≤ α₀' → 0 ≤ α₁' →
      (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀ →
    ∀ (C₁₇ : ℝ) (g : CubeGauge Q n hn k α₀' α₁' (baseSite S n k)), (∀ q U A', g.w q U A' = c.w q U) →
      0 ≤ C₁₇ → 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1 →
      (∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' q U A' →
        ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
          ∀ x ∈ fineSet S (cube0 S n k), g.w q U A' x = wr x * wc x ∧
            ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) →
    ∀ (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J A' : XBonds S (cube0 S n k) → Mat),
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' (cubeMkPair n k A' U J) U A' →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) (g.h (cubeMkPair n k A' U J) U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) (g.h (cubeMkPair n k A' U J) U A') ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S (cubeMkPair n k A' U J)).gauge (cubeTheta g (cubeMkPair n k A' U J) U A') μ x =
          expU ((Complex.I * aC S) • g.h (cubeMkPair n k A' U J) U A' μ x)) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S (cube4 S n k) n (pairConfig S (cubeMkPair n k A' U J)) Q.βd η H →
    -- the second representative
    ∀ (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) U' A'', (∀ x, u x ∈ G.complexified) →
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' (gaugePair S u (cubeMkPair n k A' U J)) U' A'' →
    ∀ μ : Mat, μ ∈ G.lieC → ‖μ‖ ≤ 1 / 8 → u (baseSite S n k) = expU (Complex.I • μ) →
    -- the box
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) m) Z → Z ⊆ cube4 S n k →
    ∀ (cZ : ZoneChart S Q Z j (hjn.trans (Nat.le_of_succ_le hn))) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : RegularTerms (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
      Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 →
      Cct * (sp S.L S.k j / sp S.L S.k n) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ min α₀ α₁ →
      boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm cZ T.E X z)
          (g.h (gaugePair S u (cubeMkPair n k A' U J)) U' A'')
          (cubeAp S n k (cubeTheta g (gaugePair S u (cubeMkPair n k A' U J)) U' A'') (AdF1 u H))
          (cubeFieldA S (cubeTheta g (gaugePair S u (cubeMkPair n k A' U J)) U' A'') (stepZeta S n k) (AdF1 u H)) =
        boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm cZ T.E X z) (g.h (cubeMkPair n k A' U J) U A')
          (cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H)
          (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (stepZeta S n k) H) := by
  classical
  obtain ⟨c₀S, Ccu, hc₀S, hCcu, hSet⟩ := cube_terms_setting G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₁, hc₁, hTC⟩ := cube_theta_cov_C G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨aF, c₂₀F, C₂₀F, cF, rF, haF, hc₂₀F, -, -, -, hBF⟩ := box_function_term G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨aI, cI, rI, haI, hcI, hrI, hIT⟩ := invReal_term G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀B, K₀B, hc₀B, hK₀B, hBS⟩ := boxB_sizes G hG hGc R₀ P₀ hP₀
  set Pn := ‖lieCProj hG‖ with hPndef
  have hPn : 0 ≤ Pn := norm_nonneg _
  set K := 6 * K₀B * (Pn + 1) with hKdef
  have hK : 0 ≤ K := by positivity
  refine ⟨min c₀S c₁, min aF aI, 3 / c₀B + K / c₂₀F + 2 * K / cI + 2 * K / rI + 1, lt_min hc₀S hc₁,
    lt_min haF haI, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd h10 hM6 n hn hn1 k c α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16 hdec U J A' hq hh1 hh2
    hgauge H η hη hHl hH u U' A'' hu hq' μ hμ hμn hu0 j hj1 hjn m hjm hmn Z hZm hZ4 cZ X hXl hfarX α₀ α₁ E₀ κ hα₀ hα₁
    hα₀a hα₁a T z hz hC1 hC2
  set Cct := 3 / c₀B + K / c₂₀F + 2 * K / cI + 2 * K / rI + 1 with hCctdef
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hmk : m ≤ S.k := hmn.trans hnk
  have hj : j ≤ S.k := hjn.trans hnk
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  set hr := sp S.L S.k j / sp S.L S.k n with hrdef
  have hr0 : 0 < hr := div_pos hspj hspn
  have hr1 : hr ≤ 1 := (div_le_one hspn).2 (Lattices.SeqDom.sp_mono S hjn)
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  set γ₀ := C₁₇ * (S.L : ℝ) ^ S.mM * α₀' with hγ₀def
  have hγ₀ : 0 ≤ γ₀ := by positivity
  have hαγ : 0 < η + γ₀ := by positivity
  set w := hr * (η + γ₀) with hwdef
  have hw0 : 0 < w := by positivity
  have hwle : w ≤ η + γ₀ := mul_le_of_le_one_left hαγ.le hr1
  -- the conditions
  have t1 : 0 ≤ 3 / c₀B := by positivity
  have t2 : 0 ≤ K / c₂₀F := by positivity
  have t3 : 0 ≤ 2 * K / cI := by positivity
  have t4 : 0 ≤ 2 * K / rI := by positivity
  have hCw : Cct * w ≤ min α₀ α₁ := by rw [hwdef, ← mul_assoc]; exact hC2
  have hfrom1 : ∀ {x : ℝ}, 0 ≤ x → x ≤ Cct → x * (η + γ₀) ≤ 1 := fun {x} h0 h1 =>
    (mul_le_mul_of_nonneg_right h1 hαγ.le).trans hC1
  have hfromw : ∀ {x : ℝ}, 0 ≤ x → x ≤ Cct → x * w ≤ min α₀ α₁ := fun {x} h0 h1 =>
    (mul_le_mul_of_nonneg_right h1 hw0.le).trans hCw
  have hcB : 3 * w ≤ c₀B := by
    have h := hfrom1 t1 (by rw [hCctdef]; linarith only [t2, t3, t4])
    rw [div_mul_eq_mul_div, div_le_one hc₀B] at h
    linarith only [h, hwle]
  have hK1 : K * w ≤ c₂₀F * min α₀ α₁ := by
    have h := hfromw t2 (by rw [hCctdef]; linarith only [t1, t3, t4])
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₂₀F] at h
    linarith only [h]
  have hK2 : 2 * (K * w) ≤ cI * min α₀ α₁ := by
    have h := hfromw t3 (by rw [hCctdef]; linarith only [t1, t2, t4])
    rw [div_mul_eq_mul_div, div_le_iff₀ hcI] at h
    linarith only [h]
  have hK3 : 2 * (K * w) ≤ rI := by
    have h := hfrom1 t4 (by rw [hCctdef]; linarith only [t1, t2, t3])
    rw [div_mul_eq_mul_div, div_le_iff₀ hrI] at h
    have := mul_le_mul_of_nonneg_left hwle (by positivity : (0 : ℝ) ≤ 2 * K)
    linarith only [h, this]
  set r := min (2 * c₂₀F * min α₀ α₁) (min rI (cI * min α₀ α₁)) with hrdef'
  have hKr : K * w < r := by
    have hKw : 0 ≤ K * w := by positivity
    refine lt_min (by nlinarith only [hK1, hc₂₀F, hmn0]) (lt_min (by linarith only [hK3, hKw, hrI]) ?_)
    by_cases hz : K * w = 0
    · rw [hz]; positivity
    · have : 0 < K * w := lt_of_le_of_ne hKw (Ne.symm hz)
      linarith only [hK2, this]
  -- the setting
  obtain ⟨hΘC, hΘK, -, -⟩ := hSet S Q hSL hSame hϱ hM h10 hM6 n hn hn1 k c hα₀' hα₁' (hsm.trans (min_le_left _ _))
    C₁₇ g hgw hC₁₇ h16 hdec _ U A' hq hh1 hh2 hgauge H η hH
  have hhl : ∀ μ x, g.h (cubeMkPair n k A' U J) U A' μ x ∈ G.lieC := g.lie _ U A' hq
  have hHs : sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η := hH.sup
  obtain ⟨hAl, hδl, -, hAb, hδb, -⟩ := cube_fields hG hnk k hΘC hΘK hHl hHs hM6 hjn
  -- the laws of the gauge of the cube
  have hlaw := hTC c₁ hc₁ le_rfl S Q hSL hSame hϱ hM h10 n hn k hα₀' hα₁' (hsm.trans (min_le_right _ _)) g _ U A' u
    U' A'' hu hq hq'
  obtain ⟨-, -, -, -, -, hhlaw⟩ := g.cov _ U A' u U' A'' hu hq hq'
  have hh' : g.h (gaugePair S u (cubeMkPair n k A' U J)) U' A'' =
      AdF1 (fun _ => u (baseSite S n k)) (g.h (cubeMkPair n k A' U J) U A') := funext fun μ' => funext fun y => hhlaw μ' y
  have hζ : ∀ x, stepZeta S n k x ≠ 0 → S.ef x ∈ cube0 S n k := fun x hx =>
    cube4_sub_cube0 S hnk k (stepZeta_deep S hnk k hx (S.ef x) (by rw [dist_self]; positivity))
  rw [hh', cubeAp_conj S hnk k _ _ u _ hlaw H, cubeFieldA_conj S k _ _ u _ hlaw (stepZeta S n k) hζ H]
  -- `boxInt_conj`
  have hc : u (baseSite S n k) ∈ G.complexified := by
    rw [hu0]; exact Subgroup.subset_closure ⟨μ, hμ, rfl⟩
  have hZj : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z := isCubeUnion_lower S hmk (by omega) hZm
  obtain ⟨hcol, hRM, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZj
  obtain ⟨hhol, -⟩ := hBF S Q hSL hSame hϱ hM hβd hmk hj1 hjm hZj cZ hXl hfarX hα₀ hα₁
    (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) T z hz
  have hinv := hIT S Q hSL hSame hϱ hM hβd hmk hj1 hjm hZj cZ hXl hfarX hα₀ hα₁
    (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) T z hz
  have hrpos : 0 < r := lt_of_le_of_lt (by positivity) hKr
  refine boxInt_conj hGc hG Q Z hj hcol hRM _ hrpos (fun B hB => (hhol B (hB.trans_le (min_le_left _ _))).1)
    (fun B hBr hB g' hg' => inv_conj_real hinv B hBr (hB.trans_le (min_le_right _ _)) hg') _ hc _ _ _
    (fun t ht => ?_)
  -- along `t𝐀'`
  have hsub := cube4_sub_cube0 S hnk k
  have ht1 : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  have hhb : ∀ μ' x, x ∈ bondsOf (fineSet S Z) μ' →
      sp S.L S.k j * ‖g.h (cubeMkPair n k A' U J) U A' μ' x‖ ≤ hr * γ₀ := fun μ' x hx => by
    have h1 : ‖g.h (cubeMkPair n k A' U J) U A' μ' x‖ ≤ sup1On S (cube4 S n k) (g.h (cubeMkPair n k A' U J) U A') :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube4 S n k)) q.1)
        (f := fun q => ‖g.h (cubeMkPair n k A' U J) U A' q.1 q.2‖) (a := (μ', x)) ⟨hZ4 hx.1, hZ4 hx.2⟩
    have h2 : sp S.L S.k n * ‖g.h (cubeMkPair n k A' U J) U A' μ' x‖ ≤ γ₀ := by
      have := mul_le_mul_of_nonneg_left h1 hspn.le
      have h3 : sp S.L S.k n * sup1On S (cube4 S n k) (g.h (cubeMkPair n k A' U J) U A') ≤
          sp S.L S.k (n + 1) * sup1On S (cube4 S n k) (g.h (cubeMkPair n k A' U J) U A') :=
        mul_le_mul_of_nonneg_right (Lattices.SeqDom.sp_mono S (Nat.le_succ n)) (supOn_nonneg fun _ => norm_nonneg _)
      linarith only [this, h3, hh1]
    rw [hrdef, div_mul_eq_mul_div, le_div_iff₀ hspn]
    nlinarith only [h2, hspj]
  have hl : ∀ μ' x, ((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H) μ' x ∈ G.lieC :=
    fun μ' x => (G.lieCSubmodule hG).smul_mem _ (hAl μ' x)
  have hb : ∀ μ' x, x ∈ bondsOf (fineSet S Z) μ' →
      sp S.L S.k j * ‖((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H) μ' x‖ ≤
        3 * hr * η := fun μ' x _ => by
    show sp S.L S.k j * ‖(t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H μ' x‖ ≤ _
    rw [norm_smul]
    have h1 := hAb μ' x
    have h0 := norm_nonneg (cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H μ' x)
    have h2 := mul_le_mul_of_nonneg_right ht1 (mul_nonneg hspj.le h0)
    have e : sp S.L S.k j * (‖(t : ℂ)‖ * ‖cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H μ' x‖) =
        ‖(t : ℂ)‖ * (sp S.L S.k j * ‖cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H μ' x‖) := by ring
    rw [e]
    linarith only [h1, h2]
  have hδb' : ∀ μ' x, x ∈ bondsOf (fineSet S Z) μ' →
      sp S.L S.k j * ‖cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (stepZeta S n k) H μ' x‖ ≤
        3 * hr * η := fun μ' x hx => hδb μ' x ⟨hZ4 hx.1, hZ4 hx.2⟩
  have hα : 0 < 3 * hr * η := by positivity
  have hαγ' : 3 * hr * η + hr * γ₀ ≤ c₀B := by nlinarith only [hcB, hr0, hη, hγ₀]
  obtain ⟨hd, hBl, hBn, hδl', -⟩ := hBS S Q hSL hSame hϱ hM hj1 hj hZj _ _ _ hl hδl hhl
    (by positivity : (0 : ℝ) ≤ hr * γ₀) hα le_rfl hαγ' hb hδb' hhb
  have hBn' : ‖boxB Q Z j hj (g.h (cubeMkPair n k A' U J) U A')
      ((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H)‖ ≤ K * w / (2 * (Pn + 1)) := by
    refine hBn.trans ?_
    calc K₀B * (3 * hr * η + hr * γ₀) ≤ 3 * K₀B * (hr * (η + γ₀)) := by
          have := mul_nonneg hK₀B (mul_nonneg hr0.le hγ₀)
          nlinarith only [this]
      _ = K * w / (2 * (Pn + 1)) := by rw [hKdef, hwdef]; field_simp; ring
  have hKw' : 0 ≤ K * w := by positivity
  have hlt : K * w / (2 * (Pn + 1)) < r / (Pn + 1) := by
    have h1 : K * w / (2 * (Pn + 1)) ≤ K * w / (Pn + 1) :=
      div_le_div_of_nonneg_left hKw' (by positivity) (by linarith only [hPn])
    exact h1.trans_lt (div_lt_div_of_pos_right hKr (by positivity))
  have hlt2 : 2 * (K * w / (2 * (Pn + 1))) < r / (Pn + 1) := by
    rw [show 2 * (K * w / (2 * (Pn + 1))) = K * w / (Pn + 1) by field_simp]
    exact div_lt_div_of_pos_right hKr (by positivity)
  refine ⟨hd, hBl, hδl', hBn'.trans_lt hlt, ?_⟩
  have hAd := norm_AdRows_expU_le μ (boxB Q Z j hj (g.h (cubeMkPair n k A' U J) U A')
    ((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H))
  rw [← hu0] at hAd
  have hexp : Real.exp (2 * ‖μ‖) ≤ 2 := by
    have := Real.exp_le_exp.2 (show 2 * ‖μ‖ ≤ 1 / 4 by linarith only [hμn])
    linarith only [this, exp_quarter_lt_two]
  have hn0 := norm_nonneg (boxB Q Z j hj (g.h (cubeMkPair n k A' U J) U A')
    ((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H))
  calc ‖AdRowsCL (u (baseSite S n k)) (boxB Q Z j hj (g.h (cubeMkPair n k A' U J) U A')
        ((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H))‖
      ≤ Real.exp (2 * ‖μ‖) * ‖boxB Q Z j hj (g.h (cubeMkPair n k A' U J) U A')
        ((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H)‖ := hAd
    _ ≤ 2 * (K * w / (2 * (Pn + 1))) := by nlinarith only [hexp, hBn', hn0]
    _ < r / (Pn + 1) := hlt2

open Classical in
/-- **`lem:cube-terms`(v) for `𝖼^Z_𝖥`, for an action term** (see the module documentation). -/
theorem cube_terms_v_box_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb → 10 * S.L ^ S.mM < S.L ^ S.mT → 6 ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k), 1 ≤ n →
    ∀ (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k) {α₀' α₁' : ℝ}, 0 ≤ α₀' → 0 ≤ α₁' →
      (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀ →
    ∀ (C₁₇ : ℝ) (g : CubeGauge Q n hn k α₀' α₁' (baseSite S n k)), (∀ q U A', g.w q U A' = c.w q U) →
      0 ≤ C₁₇ → 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1 →
      (∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' q U A' →
        ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
          ∀ x ∈ fineSet S (cube0 S n k), g.w q U A' x = wr x * wc x ∧
            ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) →
    ∀ (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J A' : XBonds S (cube0 S n k) → Mat),
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' (cubeMkPair n k A' U J) U A' →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) (g.h (cubeMkPair n k A' U J) U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) (g.h (cubeMkPair n k A' U J) U A') ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S (cubeMkPair n k A' U J)).gauge (cubeTheta g (cubeMkPair n k A' U J) U A') μ x =
          expU ((Complex.I * aC S) • g.h (cubeMkPair n k A' U J) U A' μ x)) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S (cube4 S n k) n (pairConfig S (cubeMkPair n k A' U J)) Q.βd η H →
    -- the second representative
    ∀ (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) U' A'', (∀ x, u x ∈ G.complexified) →
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' (gaugePair S u (cubeMkPair n k A' U J)) U' A'' →
    ∀ μ : Mat, μ ∈ G.lieC → ‖μ‖ ≤ 1 / 8 → u (baseSite S n k) = expU (Complex.I • μ) →
    -- the box
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) m) Z → Z ⊆ cube4 S n k →
    ∀ (cZ : ZoneChart S Q Z j (hjn.trans (Nat.le_of_succ_le hn))) (z : Site (SequenceAverages.N0 S)),
      (∀ p ∈ actSet S j z, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist p w) →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 →
      Cct * (sp S.L S.k j / sp S.L S.k n) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ min α₀ α₁ →
      boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE cZ (dataL hG _ B)))
          (g.h (gaugePair S u (cubeMkPair n k A' U J)) U' A'')
          (cubeAp S n k (cubeTheta g (gaugePair S u (cubeMkPair n k A' U J)) U' A'') (AdF1 u H))
          (cubeFieldA S (cubeTheta g (gaugePair S u (cubeMkPair n k A' U J)) U' A'') (stepZeta S n k) (AdF1 u H)) =
        boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE cZ (dataL hG _ B))) (g.h (cubeMkPair n k A' U J) U A')
          (cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H)
          (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (stepZeta S n k) H) := by
  classical
  obtain ⟨c₀S, Ccu, hc₀S, hCcu, hSet⟩ := cube_terms_setting G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₁, hc₁, hTC⟩ := cube_theta_cov_C G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨aF, c₁₅F, c₂₀F, C₂₀F, rF, haF, -, hc₂₀F, -, -, hBF⟩ := box_function_action G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨rI, hrI, hIT⟩ := invReal_action G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cI, hcId⟩ : ∃ x : ℝ, x = P₀.C_d * (P₀.aV1' / P₀.C_d') := ⟨_, rfl⟩
  have hcI : 0 < cI := by
    rw [hcId]; exact mul_pos (zero_lt_one.trans_le P₀.one_le_C_d) (div_pos P₀.aV1'_pos P₀.C_d'_pos)
  obtain ⟨c₀B, K₀B, hc₀B, hK₀B, hBS⟩ := boxB_sizes G hG hGc R₀ P₀ hP₀
  set Pn := ‖lieCProj hG‖ with hPndef
  have hPn : 0 ≤ Pn := norm_nonneg _
  set K := 6 * K₀B * (Pn + 1) with hKdef
  have hK : 0 ≤ K := by positivity
  refine ⟨min c₀S c₁, aF, 3 / c₀B + K / c₂₀F + 2 * K / cI + 2 * K / rI + 1, lt_min hc₀S hc₁,
    haF, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd h10 hM6 n hn hn1 k c α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16 hdec U J A' hq hh1 hh2
    hgauge H η hη hHl hH u U' A'' hu hq' μ hμ hμn hu0 j hj1 hjn m hjm hmn Z hZm hZ4 cZ z hfarX α₀ α₁ hα₀ hα₁
    hα₀a hα₁a hC1 hC2
  set Cct := 3 / c₀B + K / c₂₀F + 2 * K / cI + 2 * K / rI + 1 with hCctdef
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hmk : m ≤ S.k := hmn.trans hnk
  have hj : j ≤ S.k := hjn.trans hnk
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  set hr := sp S.L S.k j / sp S.L S.k n with hrdef
  have hr0 : 0 < hr := div_pos hspj hspn
  have hr1 : hr ≤ 1 := (div_le_one hspn).2 (Lattices.SeqDom.sp_mono S hjn)
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  set γ₀ := C₁₇ * (S.L : ℝ) ^ S.mM * α₀' with hγ₀def
  have hγ₀ : 0 ≤ γ₀ := by positivity
  have hαγ : 0 < η + γ₀ := by positivity
  set w := hr * (η + γ₀) with hwdef
  have hw0 : 0 < w := by positivity
  have hwle : w ≤ η + γ₀ := mul_le_of_le_one_left hαγ.le hr1
  -- the conditions
  have t1 : 0 ≤ 3 / c₀B := by positivity
  have t2 : 0 ≤ K / c₂₀F := by positivity
  have t3 : 0 ≤ 2 * K / cI := by positivity
  have t4 : 0 ≤ 2 * K / rI := by positivity
  have hCw : Cct * w ≤ min α₀ α₁ := by rw [hwdef, ← mul_assoc]; exact hC2
  have hfrom1 : ∀ {x : ℝ}, 0 ≤ x → x ≤ Cct → x * (η + γ₀) ≤ 1 := fun {x} h0 h1 =>
    (mul_le_mul_of_nonneg_right h1 hαγ.le).trans hC1
  have hfromw : ∀ {x : ℝ}, 0 ≤ x → x ≤ Cct → x * w ≤ min α₀ α₁ := fun {x} h0 h1 =>
    (mul_le_mul_of_nonneg_right h1 hw0.le).trans hCw
  have hcB : 3 * w ≤ c₀B := by
    have h := hfrom1 t1 (by rw [hCctdef]; linarith only [t2, t3, t4])
    rw [div_mul_eq_mul_div, div_le_one hc₀B] at h
    linarith only [h, hwle]
  have hK1 : K * w ≤ c₂₀F * min α₀ α₁ := by
    have h := hfromw t2 (by rw [hCctdef]; linarith only [t1, t3, t4])
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₂₀F] at h
    linarith only [h]
  have hK2 : 2 * (K * w) ≤ cI := by
    have h := hfrom1 t3 (by rw [hCctdef]; linarith only [t1, t2, t4])
    rw [div_mul_eq_mul_div, div_le_iff₀ hcI] at h
    have := mul_le_mul_of_nonneg_left hwle (by positivity : (0 : ℝ) ≤ 2 * K)
    linarith only [h, this]
  have hK3 : 2 * (K * w) ≤ rI := by
    have h := hfrom1 t4 (by rw [hCctdef]; linarith only [t1, t2, t3])
    rw [div_mul_eq_mul_div, div_le_iff₀ hrI] at h
    have := mul_le_mul_of_nonneg_left hwle (by positivity : (0 : ℝ) ≤ 2 * K)
    linarith only [h, this]
  set r := min (2 * c₂₀F * min α₀ α₁) (min rI cI) with hrdef'
  have hKr : K * w < r := by
    have hKw : 0 ≤ K * w := by positivity
    refine lt_min (by nlinarith only [hK1, hc₂₀F, hmn0]) (lt_min (by linarith only [hK3, hKw, hrI]) ?_)
    by_cases hz : K * w = 0
    · rw [hz]; positivity
    · have : 0 < K * w := lt_of_le_of_ne hKw (Ne.symm hz)
      linarith only [hK2, this]
  -- the setting
  obtain ⟨hΘC, hΘK, -, -⟩ := hSet S Q hSL hSame hϱ hM h10 hM6 n hn hn1 k c hα₀' hα₁' (hsm.trans (min_le_left _ _))
    C₁₇ g hgw hC₁₇ h16 hdec _ U A' hq hh1 hh2 hgauge H η hH
  have hhl : ∀ μ x, g.h (cubeMkPair n k A' U J) U A' μ x ∈ G.lieC := g.lie _ U A' hq
  have hHs : sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η := hH.sup
  obtain ⟨hAl, hδl, -, hAb, hδb, -⟩ := cube_fields hG hnk k hΘC hΘK hHl hHs hM6 hjn
  -- the laws of the gauge of the cube
  have hlaw := hTC c₁ hc₁ le_rfl S Q hSL hSame hϱ hM h10 n hn k hα₀' hα₁' (hsm.trans (min_le_right _ _)) g _ U A' u
    U' A'' hu hq hq'
  obtain ⟨-, -, -, -, -, hhlaw⟩ := g.cov _ U A' u U' A'' hu hq hq'
  have hh' : g.h (gaugePair S u (cubeMkPair n k A' U J)) U' A'' =
      AdF1 (fun _ => u (baseSite S n k)) (g.h (cubeMkPair n k A' U J) U A') := funext fun μ' => funext fun y => hhlaw μ' y
  have hζ : ∀ x, stepZeta S n k x ≠ 0 → S.ef x ∈ cube0 S n k := fun x hx =>
    cube4_sub_cube0 S hnk k (stepZeta_deep S hnk k hx (S.ef x) (by rw [dist_self]; positivity))
  rw [hh', cubeAp_conj S hnk k _ _ u _ hlaw H, cubeFieldA_conj S k _ _ u _ hlaw (stepZeta S n k) hζ H]
  -- `boxInt_conj`
  have hc : u (baseSite S n k) ∈ G.complexified := by
    rw [hu0]; exact Subgroup.subset_closure ⟨μ, hμ, rfl⟩
  have hZj : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z := isCubeUnion_lower S hmk (by omega) hZm
  obtain ⟨hcol, hRM, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZj
  obtain ⟨hhol, -⟩ := hBF S Q hSL hSame hϱ hM hβd hmk hj1 hjm hZj cZ z hfarX hα₀ hα₁ hα₀a hα₁a
  have e_Cd : Q.P.C_d = P₀.C_d := hSame.2.2.2.2.2.2.1
  have e_Cd' : Q.P.C_d' = P₀.C_d' := hSame.2.2.2.2.2.2.2.1
  have e_aV1' : Q.P.aV1' = P₀.aV1' := hSame.2.2.2.2.2.2.2.2.2.1
  have hCdQ : Q.P.C_d * cubeEps S Q = cI := by rw [hcId]; unfold cubeEps; rw [e_Cd, e_aV1', e_Cd']
  have hinv := hIT S Q hSL hSame hϱ hM hj1 hj hZj cZ (hBase S.L j z) (corner_of_far S z hfarX)
  rw [hCdQ] at hinv
  have hrpos : 0 < r := lt_of_le_of_lt (by positivity) hKr
  refine boxInt_conj hGc hG Q Z hj hcol hRM _ hrpos (fun B hB => (hhol B (hB.trans_le (min_le_left _ _))).1)
    (fun B hBr hB g' hg' => inv_conj_real hinv B hBr (hB.trans_le (min_le_right _ _)) hg') _ hc _ _ _
    (fun t ht => ?_)
  -- along `t𝐀'`
  have hsub := cube4_sub_cube0 S hnk k
  have ht1 : ‖(t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  have hhb : ∀ μ' x, x ∈ bondsOf (fineSet S Z) μ' →
      sp S.L S.k j * ‖g.h (cubeMkPair n k A' U J) U A' μ' x‖ ≤ hr * γ₀ := fun μ' x hx => by
    have h1 : ‖g.h (cubeMkPair n k A' U J) U A' μ' x‖ ≤ sup1On S (cube4 S n k) (g.h (cubeMkPair n k A' U J) U A') :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube4 S n k)) q.1)
        (f := fun q => ‖g.h (cubeMkPair n k A' U J) U A' q.1 q.2‖) (a := (μ', x)) ⟨hZ4 hx.1, hZ4 hx.2⟩
    have h2 : sp S.L S.k n * ‖g.h (cubeMkPair n k A' U J) U A' μ' x‖ ≤ γ₀ := by
      have := mul_le_mul_of_nonneg_left h1 hspn.le
      have h3 : sp S.L S.k n * sup1On S (cube4 S n k) (g.h (cubeMkPair n k A' U J) U A') ≤
          sp S.L S.k (n + 1) * sup1On S (cube4 S n k) (g.h (cubeMkPair n k A' U J) U A') :=
        mul_le_mul_of_nonneg_right (Lattices.SeqDom.sp_mono S (Nat.le_succ n)) (supOn_nonneg fun _ => norm_nonneg _)
      linarith only [this, h3, hh1]
    rw [hrdef, div_mul_eq_mul_div, le_div_iff₀ hspn]
    nlinarith only [h2, hspj]
  have hl : ∀ μ' x, ((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H) μ' x ∈ G.lieC :=
    fun μ' x => (G.lieCSubmodule hG).smul_mem _ (hAl μ' x)
  have hb : ∀ μ' x, x ∈ bondsOf (fineSet S Z) μ' →
      sp S.L S.k j * ‖((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H) μ' x‖ ≤
        3 * hr * η := fun μ' x _ => by
    show sp S.L S.k j * ‖(t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H μ' x‖ ≤ _
    rw [norm_smul]
    have h1 := hAb μ' x
    have h0 := norm_nonneg (cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H μ' x)
    have h2 := mul_le_mul_of_nonneg_right ht1 (mul_nonneg hspj.le h0)
    have e : sp S.L S.k j * (‖(t : ℂ)‖ * ‖cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H μ' x‖) =
        ‖(t : ℂ)‖ * (sp S.L S.k j * ‖cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H μ' x‖) := by ring
    rw [e]
    linarith only [h1, h2]
  have hδb' : ∀ μ' x, x ∈ bondsOf (fineSet S Z) μ' →
      sp S.L S.k j * ‖cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (stepZeta S n k) H μ' x‖ ≤
        3 * hr * η := fun μ' x hx => hδb μ' x ⟨hZ4 hx.1, hZ4 hx.2⟩
  have hα : 0 < 3 * hr * η := by positivity
  have hαγ' : 3 * hr * η + hr * γ₀ ≤ c₀B := by nlinarith only [hcB, hr0, hη, hγ₀]
  obtain ⟨hd, hBl, hBn, hδl', -⟩ := hBS S Q hSL hSame hϱ hM hj1 hj hZj _ _ _ hl hδl hhl
    (by positivity : (0 : ℝ) ≤ hr * γ₀) hα le_rfl hαγ' hb hδb' hhb
  have hBn' : ‖boxB Q Z j hj (g.h (cubeMkPair n k A' U J) U A')
      ((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H)‖ ≤ K * w / (2 * (Pn + 1)) := by
    refine hBn.trans ?_
    calc K₀B * (3 * hr * η + hr * γ₀) ≤ 3 * K₀B * (hr * (η + γ₀)) := by
          have := mul_nonneg hK₀B (mul_nonneg hr0.le hγ₀)
          nlinarith only [this]
      _ = K * w / (2 * (Pn + 1)) := by rw [hKdef, hwdef]; field_simp; ring
  have hKw' : 0 ≤ K * w := by positivity
  have hlt : K * w / (2 * (Pn + 1)) < r / (Pn + 1) := by
    have h1 : K * w / (2 * (Pn + 1)) ≤ K * w / (Pn + 1) :=
      div_le_div_of_nonneg_left hKw' (by positivity) (by linarith only [hPn])
    exact h1.trans_lt (div_lt_div_of_pos_right hKr (by positivity))
  have hlt2 : 2 * (K * w / (2 * (Pn + 1))) < r / (Pn + 1) := by
    rw [show 2 * (K * w / (2 * (Pn + 1))) = K * w / (Pn + 1) by field_simp]
    exact div_lt_div_of_pos_right hKr (by positivity)
  refine ⟨hd, hBl, hδl', hBn'.trans_lt hlt, ?_⟩
  have hAd := norm_AdRows_expU_le μ (boxB Q Z j hj (g.h (cubeMkPair n k A' U J) U A')
    ((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H))
  rw [← hu0] at hAd
  have hexp : Real.exp (2 * ‖μ‖) ≤ 2 := by
    have := Real.exp_le_exp.2 (show 2 * ‖μ‖ ≤ 1 / 4 by linarith only [hμn])
    linarith only [this, exp_quarter_lt_two]
  have hn0 := norm_nonneg (boxB Q Z j hj (g.h (cubeMkPair n k A' U J) U A')
    ((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H))
  calc ‖AdRowsCL (u (baseSite S n k)) (boxB Q Z j hj (g.h (cubeMkPair n k A' U J) U A')
        ((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H))‖
      ≤ Real.exp (2 * ‖μ‖) * ‖boxB Q Z j hj (g.h (cubeMkPair n k A' U J) U A')
        ((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H)‖ := hAd
    _ ≤ 2 * (K * w / (2 * (Pn + 1))) := by nlinarith only [hexp, hBn', hn0]
    _ < r / (Pn + 1) := hlt2

end RetainedSmallField
end CoreLean

end
