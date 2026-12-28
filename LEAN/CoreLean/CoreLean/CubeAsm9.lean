module

public import CoreLean.NearPartPrep
public import CoreLean.CubeAsm8
public import CoreLean.CubeInv6G

@[expose] public section

/-! # `lem:cube-terms`(v) at two representatives: the term of the near function

BALABAN_CORE.tex (`959793639893`), `lem:cube-terms`(v), for the numbers `𝗇_𝖥`, with the second case of its proof:
"`𝒫` … the set with the two radii `2r_o` and `2r` in the second, a convex open set which is invariant under the
conjugations by the constants of `G`".

`cube_terms_v_near` (for a term): the number `𝗇_𝖥` (the box `□₀`, `𝐀₁ = Ad_Θ(ζ̃_□𝓗)`, `δ𝐀 = Ad_Θ(ζ_□𝓗)`) at the
second representative `q^u` with `Ad_u𝓗` is that at `q` with `𝓗`. The laws of the gauge of the cube give the fields
`Ad_c` of the old ones (`cube_theta_cov_C`, `CubeGauge.cov`, `cubeFieldA_conj`), and `boxInt_conj_two` applies with
the set with the two radii `2c₂₀𝗆` on the bonds within `½Ma_n` of `X` and `C_dε/2` (`box_function_term`, under the
condition on `M`), the real invariance on the ball `min(r_I, c_I𝗆, 2c₂₀𝗆, C_dε/2)` (`invReal_term`), and the data
along `t𝐀₁` within the radii `/(4(P + 1))` (`near_data_two`).
The constant `c = u(x_□)` may be either kind of `GoodConst`: `e^{iμ}` with `μ ∈ 𝔤^c`, `‖μ‖ ⩽ 1/8`, or an element of `G`
(the last statement of (v): "This applies to every gauge transformation `u` of the sites of `□₀` with values in `G`").
* `cube_terms_v_near`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`lem:cube-terms`(v) for `𝗇_𝖥`, for a term** (see the module documentation). -/
theorem cube_terms_v_near (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (β : ℝ) (cζ : ℝ)
    (hcζ : 0 ≤ cζ) :
    ∃ c₀ a Cct CM : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < CM ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb → Q.βd = β → 10 * S.L ^ S.mM < S.L ^ S.mT →
      6 ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k), 1 ≤ n →
    ∀ (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k)
      (ζ : Site (SequenceAverages.N0 S) → ℝ), CubeZetaHyp S n k cζ ζ → ∀ {α₀' α₁' : ℝ}, 0 ≤ α₀' → 0 ≤ α₁' →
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
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) (g.h (cubeMkPair n k A' U J) U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S (cubeMkPair n k A' U J)).gauge (cubeTheta g (cubeMkPair n k A' U J) U A') μ x =
          expU ((Complex.I * aC S) • g.h (cubeMkPair n k A' U J) U A' μ x)) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S (cube4 S n k) n (pairConfig S (cubeMkPair n k A' U J)) Q.βd η H →
    -- the second representative
    ∀ (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) U' A'', (∀ x, u x ∈ G.complexified) →
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' (gaugePair S u (cubeMkPair n k A' U J)) U' A'' →
    GoodConst G (u (baseSite S n k)) →
    -- the term
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n)
      (c' : ZoneChart S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))
      {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X → X ⊆ cube3 S n k →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
      Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 →
      Cct * (sp S.L S.k j / sp S.L S.k n) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ min α₀ α₁ →
      boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm c' T.E X z)
          (g.h (gaugePair S u (cubeMkPair n k A' U J)) U' A'')
          (cubeFieldA S (cubeTheta g (gaugePair S u (cubeMkPair n k A' U J)) U' A'') (outerZeta S n k) (AdF1 u H))
          (cubeFieldA S (cubeTheta g (gaugePair S u (cubeMkPair n k A' U J)) U' A'') ζ (AdF1 u H)) =
        boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm c' T.E X z)
          (g.h (cubeMkPair n k A' U J) U A')
          (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (outerZeta S n k) H)
          (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H) := by
  classical
  obtain ⟨c₀S, Ccu0, hc₀S, hCcu0, hSet⟩ := cube_terms_setting G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨Ccu, hCcudef⟩ : ∃ C : ℝ, C = Ccu0 * (1 + cζ) := ⟨_, rfl⟩
  have hCcu : 0 < Ccu := by rw [hCcudef]; positivity
  obtain ⟨c₁, hc₁, hTC⟩ := cube_theta_cov_C G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨aF, c₂₀F, C₂₀F, cF, rF, haF, hc₂₀F, hC₂₀F, -, -, hBF⟩ := box_function_term G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨aI, cI, rI, haI, hcI, hrI, hIT⟩ := invReal_term G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀D, KD, hc₀D, hKD, hND⟩ := near_data_two G hG hGc R₀ P₀ hP₀ β
  obtain ⟨Cdε, hCdεd⟩ : ∃ x : ℝ, x = P₀.C_d * (P₀.aV1' / P₀.C_d') := ⟨_, rfl⟩
  have hCdε : 0 < Cdε := by
    rw [hCdεd]; exact mul_pos (zero_lt_one.trans_le P₀.one_le_C_d) (div_pos P₀.aV1'_pos P₀.C_d'_pos)
  set Pn := ‖lieCProj hG‖ with hPndef
  have hPn : 0 ≤ Pn := norm_nonneg _
  set K := 16 * (Pn + 1) * KD * (Ccu + 1) with hKdef
  have hK : 0 ≤ K := by positivity
  refine ⟨min c₀S c₁, min aF aI, (Ccu + 1) / c₀D + K / c₂₀F + K / Cdε + 1, C₂₀F, lt_min hc₀S hc₁,
    lt_min haF haI, by positivity, hC₂₀F, ?_⟩
  intro S Q hSL hSame hϱ hM hβd hββ h10 hM6 n hn hn1 k c ζ hζ α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16 hdec U J A' hq
    hh1 hh2 hland hgauge H η hη hHl hH u U' A'' hu hq' hgood j hj1 hjn c' X hXl hX3 α₀ α₁ E₀ κ hα₀ hα₁ hα₀a
    hα₁a T z hz hMc hδM hC1 hC2
  set Cct := (Ccu + 1) / c₀D + K / c₂₀F + K / Cdε + 1 with hCctdef
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hj : j ≤ S.k := hjn.trans hnk
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  set hr := sp S.L S.k j / sp S.L S.k n with hrdef
  have hr0 : 0 < hr := div_pos hspj hspn
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  set γ₀ := C₁₇ * (S.L : ℝ) ^ S.mM * α₀' with hγ₀def
  have hγ₀ : 0 ≤ γ₀ := by positivity
  have hαγ : 0 < η + γ₀ := by positivity
  -- the conditions
  have t1 : 0 ≤ (Ccu + 1) / c₀D := by positivity
  have t2 : 0 ≤ K / c₂₀F := by positivity
  have t3 : 0 ≤ K / Cdε := by positivity
  have hα₂ : 0 < Ccu * η := by positivity
  have hsum : Ccu * η + γ₀ ≤ (Ccu + 1) * (η + γ₀) := by nlinarith only [hCcu, hη, hγ₀]
  have hcD : Ccu * η + γ₀ ≤ c₀D := by
    have h := (mul_le_mul_of_nonneg_right (by rw [hCctdef]; linarith only [t2, t3] : (Ccu + 1) / c₀D ≤ Cct)
      hαγ.le).trans hC1
    rw [div_mul_eq_mul_div, div_le_one hc₀D] at h
    linarith only [h, hsum]
  have hKr1 : KD * hr * (Ccu * η + γ₀) < 2 * c₂₀F * min α₀ α₁ / (Pn + 1) / 4 := by
    have h := (mul_le_mul_of_nonneg_right (by rw [hCctdef]; linarith only [t1, t3] : K / c₂₀F ≤ Cct)
      (by positivity : (0 : ℝ) ≤ hr * (η + γ₀))).trans
        (show Cct * (hr * (η + γ₀)) ≤ min α₀ α₁ by rw [← mul_assoc]; exact hC2)
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₂₀F] at h
    have h2 : KD * hr * (Ccu * η + γ₀) ≤ KD * (Ccu + 1) * (hr * (η + γ₀)) := by
      have := mul_le_mul_of_nonneg_left hsum (mul_nonneg hKD hr0.le)
      nlinarith only [this]
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), lt_div_iff₀ (by positivity)]
    have h3 : K * (hr * (η + γ₀)) = 16 * (Pn + 1) * (KD * (Ccu + 1) * (hr * (η + γ₀))) := by rw [hKdef]; ring
    nlinarith only [h, h2, h3, hc₂₀F, hmn0, hPn, hKD]
  have hKr2 : KD * (Ccu * η + γ₀) < Cdε / 2 / (Pn + 1) / 4 := by
    have h := (mul_le_mul_of_nonneg_right (by rw [hCctdef]; linarith only [t1, t2] : K / Cdε ≤ Cct) hαγ.le).trans hC1
    rw [div_mul_eq_mul_div, div_le_one hCdε] at h
    have h2 : KD * (Ccu * η + γ₀) ≤ KD * (Ccu + 1) * (η + γ₀) := by
      have := mul_le_mul_of_nonneg_left hsum hKD
      nlinarith only [this]
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), lt_div_iff₀ (by positivity)]
    have h3 : K * (η + γ₀) = 16 * (Pn + 1) * (KD * (Ccu + 1) * (η + γ₀)) := by rw [hKdef]; ring
    nlinarith only [h, h2, h3, hCdε, hPn, hKD]
  -- the setting
  obtain ⟨hΘC, hΘK, hBsζ, hBo0⟩ := hSet S Q hSL hSame hϱ hM h10 hM6 n hn hn1 k c hα₀' hα₁'
    (hsm.trans (min_le_left _ _)) C₁₇ g hgw hC₁₇ h16 hdec _ U A' hq hh1 hh2 hgauge H η hH
  have hBs := hBsζ cζ ζ hcζ hζ
  rw [← hCcudef] at hBs
  have hBo := hBo0.of_le (show Ccu0 * η ≤ Ccu * η by
    rw [hCcudef]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hCcu0, hcζ]) hη.le)
  have hhl : ∀ μ x, g.h (cubeMkPair n k A' U J) U A' μ x ∈ G.lieC := g.lie _ U A' hq
  have hHs : sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η := hH.sup
  obtain ⟨-, hδl, hAl, -, -, -⟩ := cube_fields hG hnk k hζ hΘC hΘK hHl hHs hM6 hjn
  rw [hββ] at hBs hBo
  -- the laws of the gauge of the cube
  have hlaw := hTC c₁ hc₁ le_rfl S Q hSL hSame hϱ hM h10 n hn k hα₀' hα₁' (hsm.trans (min_le_right _ _)) g _ U A' u
    U' A'' hu hq hq'
  obtain ⟨-, -, -, -, -, hhlaw⟩ := g.cov _ U A' u U' A'' hu hq hq'
  have hh' : g.h (gaugePair S u (cubeMkPair n k A' U J)) U' A'' =
      AdF1 (fun _ => u (baseSite S n k)) (g.h (cubeMkPair n k A' U J) U A') :=
    funext fun μ' => funext fun y => hhlaw μ' y
  have hsub := cube4_sub_cube0 S hnk k
  have hζs : ∀ x, ζ x ≠ 0 → S.ef x ∈ cube0 S n k := fun x hx =>
    hsub (hζ.deep x hx (S.ef x) (by rw [dist_self]; positivity))
  have hζo : ∀ x, outerZeta S n k x ≠ 0 → S.ef x ∈ cube0 S n k := fun x hx =>
    hsub (outerZeta_deep S hnk hM6 k hx (S.ef x) (by rw [dist_self]; positivity))
  rw [hh', cubeFieldA_conj S k _ _ u _ hlaw (outerZeta S n k) hζo H,
    cubeFieldA_conj S k _ _ u _ hlaw ζ hζs H]
  -- the zone of `□₀` and the function of the term
  have h0j := cube0_isCubeUnion_lower S hn k hj1 (by omega)
  obtain ⟨hcol0, hRM0, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj h0j
  have hs := gridSide_pos S S.mM n
  have hfar0 : ∀ z' ∈ X, ∀ w ∉ cube0 S n k, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z' w := fun z' hz' w hw => by
    have hball := near_ball_cube4 S hn k (hX3 hz') (p := z') (r := gridSide S (S.L ^ S.mM) n / 2)
      (by rw [dist_self]; linarith only [hs])
    by_contra hlt
    push Not at hlt
    exact hw (hsub (hball w (by rw [dist_comm]; exact hlt.le)))
  obtain ⟨-, -, -, -, hlast⟩ := hBF S Q hSL hSame hϱ hM hβd hnk hj1 hjn h0j c' hXl hfar0 hα₀ hα₁
    (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) T z hz
  obtain ⟨hhol2, -⟩ := hlast hMc
  have hinv := hIT S Q hSL hSame hϱ hM hβd hnk hj1 hjn h0j c' hXl hfar0 hα₀ hα₁
    (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) T z hz
  have e_Cd : Q.P.C_d = P₀.C_d := hSame.2.2.2.2.2.2.1
  have e_Cd' : Q.P.C_d' = P₀.C_d' := hSame.2.2.2.2.2.2.2.1
  have e_aV1' : Q.P.aV1' = P₀.aV1' := hSame.2.2.2.2.2.2.2.2.2.1
  have hCdQ : Q.P.C_d * cubeEps S Q = Cdε := by rw [hCdεd]; unfold cubeEps; rw [e_Cd, e_aV1', e_Cd']
  have hr₁ : 0 < 2 * c₂₀F * min α₀ α₁ := by positivity
  have hr₂ : 0 < Cdε / 2 := by positivity
  set r₀ := min (min rI (cI * min α₀ α₁)) (min (2 * c₂₀F * min α₀ α₁) (Cdε / 2)) with hr₀def
  have hr₀ : 0 < r₀ := lt_min (lt_min hrI (by positivity)) (lt_min hr₁ hr₂)
  refine boxInt_conj_two_good hGc hG Q (cube0 S n k) hj hcol0 hRM0
    (nearBonds (zoneT S Q (cube0 S n k) j hj) X (gridSide S (S.L ^ S.mM) n / 2)) _ hr₁ hr₂
    (fun B h1 h2 => (hhol2 B h1 (by rw [hCdQ]; linarith only [h2])).1) hr₀ ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
    (fun B hBr hB g' hg' => inv_conj_real hinv B hBr (hB.trans_le (min_le_left _ _)) hg') _ hgood _ _ _
    (fun t ht => ?_)
  obtain ⟨f1, f2, f3, fl⟩ := scaled_field S hG (cube0 S n k) n β _ hα₂.le hBo.sup hBo.grad hBo.holder hAl ht.1 ht.2
  obtain ⟨hd, hBl, hδl', hBn, hBr⟩ := hND S Q hSL hSame hϱ hM hn k hj1 hjn hX3 hδM _ _ _ fl hδl hhl hα₂ hγ₀ hcD f1 f2 f3
    hBs.sup hBs.grad hBs.holder hland hh1
  refine ⟨hd, hBl, hδl', hBr.trans_lt ?_, hBn.trans_lt hKr2⟩
  rw [← hrdef]
  linarith only [hKr1]

open Classical in
/-- **`lem:cube-terms`(v) for `𝗇_𝖥`, for an action term** (see the module documentation). -/
theorem cube_terms_v_near_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (β : ℝ) (cζ : ℝ)
    (hcζ : 0 ≤ cζ) :
    ∃ c₀ a Cct CM : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < CM ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb → Q.βd = β → 10 * S.L ^ S.mM < S.L ^ S.mT →
      6 ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k), 1 ≤ n →
    ∀ (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k)
      (ζ : Site (SequenceAverages.N0 S) → ℝ), CubeZetaHyp S n k cζ ζ → ∀ {α₀' α₁' : ℝ}, 0 ≤ α₀' → 0 ≤ α₁' →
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
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) (g.h (cubeMkPair n k A' U J) U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S (cubeMkPair n k A' U J)).gauge (cubeTheta g (cubeMkPair n k A' U J) U A') μ x =
          expU ((Complex.I * aC S) • g.h (cubeMkPair n k A' U J) U A' μ x)) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S (cube4 S n k) n (pairConfig S (cubeMkPair n k A' U J)) Q.βd η H →
    -- the second representative
    ∀ (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) U' A'', (∀ x, u x ∈ G.complexified) →
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' (gaugePair S u (cubeMkPair n k A' U J)) U' A'' →
    GoodConst G (u (baseSite S n k)) →
    -- the term
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n)
      (c' : ZoneChart S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))
      (z : Site (SequenceAverages.N0 S)), actSet S j z ⊆ cube3 S n k →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
      Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 →
      Cct * (sp S.L S.k j / sp S.L S.k n) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ min α₀ α₁ →
      boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B)))
          (g.h (gaugePair S u (cubeMkPair n k A' U J)) U' A'')
          (cubeFieldA S (cubeTheta g (gaugePair S u (cubeMkPair n k A' U J)) U' A'') (outerZeta S n k) (AdF1 u H))
          (cubeFieldA S (cubeTheta g (gaugePair S u (cubeMkPair n k A' U J)) U' A'') ζ (AdF1 u H)) =
        boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B)))
          (g.h (cubeMkPair n k A' U J) U A')
          (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (outerZeta S n k) H)
          (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H) := by
  classical
  obtain ⟨c₀S, Ccu0, hc₀S, hCcu0, hSet⟩ := cube_terms_setting G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨Ccu, hCcudef⟩ : ∃ C : ℝ, C = Ccu0 * (1 + cζ) := ⟨_, rfl⟩
  have hCcu : 0 < Ccu := by rw [hCcudef]; positivity
  obtain ⟨c₁, hc₁, hTC⟩ := cube_theta_cov_C G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨aF, c₁₅F, c₂₀F, C₂₀F, rF, haF, -, hc₂₀F, hC₂₀F, -, hBF⟩ := box_function_action G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨rI, hrI, hIT⟩ := invReal_action G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₀D, KD, hc₀D, hKD, hND⟩ := near_data_two G hG hGc R₀ P₀ hP₀ β
  obtain ⟨Cdε, hCdεd⟩ : ∃ x : ℝ, x = P₀.C_d * (P₀.aV1' / P₀.C_d') := ⟨_, rfl⟩
  have hCdε : 0 < Cdε := by
    rw [hCdεd]; exact mul_pos (zero_lt_one.trans_le P₀.one_le_C_d) (div_pos P₀.aV1'_pos P₀.C_d'_pos)
  set Pn := ‖lieCProj hG‖ with hPndef
  have hPn : 0 ≤ Pn := norm_nonneg _
  set K := 16 * (Pn + 1) * KD * (Ccu + 1) with hKdef
  have hK : 0 ≤ K := by positivity
  refine ⟨min c₀S c₁, aF, (Ccu + 1) / c₀D + K / c₂₀F + K / Cdε + 1, C₂₀F, lt_min hc₀S hc₁,
    haF, by positivity, hC₂₀F, ?_⟩
  intro S Q hSL hSame hϱ hM hβd hββ h10 hM6 n hn hn1 k c ζ hζ α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16 hdec U J A' hq
    hh1 hh2 hland hgauge H η hη hHl hH u U' A'' hu hq' hgood j hj1 hjn c' z hX3 α₀ α₁ hα₀ hα₁ hα₀a
    hα₁a hMc hδM hC1 hC2
  set Cct := (Ccu + 1) / c₀D + K / c₂₀F + K / Cdε + 1 with hCctdef
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hj : j ≤ S.k := hjn.trans hnk
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  set hr := sp S.L S.k j / sp S.L S.k n with hrdef
  have hr0 : 0 < hr := div_pos hspj hspn
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  set γ₀ := C₁₇ * (S.L : ℝ) ^ S.mM * α₀' with hγ₀def
  have hγ₀ : 0 ≤ γ₀ := by positivity
  have hαγ : 0 < η + γ₀ := by positivity
  -- the conditions
  have t1 : 0 ≤ (Ccu + 1) / c₀D := by positivity
  have t2 : 0 ≤ K / c₂₀F := by positivity
  have t3 : 0 ≤ K / Cdε := by positivity
  have hα₂ : 0 < Ccu * η := by positivity
  have hsum : Ccu * η + γ₀ ≤ (Ccu + 1) * (η + γ₀) := by nlinarith only [hCcu, hη, hγ₀]
  have hcD : Ccu * η + γ₀ ≤ c₀D := by
    have h := (mul_le_mul_of_nonneg_right (by rw [hCctdef]; linarith only [t2, t3] : (Ccu + 1) / c₀D ≤ Cct)
      hαγ.le).trans hC1
    rw [div_mul_eq_mul_div, div_le_one hc₀D] at h
    linarith only [h, hsum]
  have hKr1 : KD * hr * (Ccu * η + γ₀) < 2 * c₂₀F * min α₀ α₁ / (Pn + 1) / 4 := by
    have h := (mul_le_mul_of_nonneg_right (by rw [hCctdef]; linarith only [t1, t3] : K / c₂₀F ≤ Cct)
      (by positivity : (0 : ℝ) ≤ hr * (η + γ₀))).trans
        (show Cct * (hr * (η + γ₀)) ≤ min α₀ α₁ by rw [← mul_assoc]; exact hC2)
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₂₀F] at h
    have h2 : KD * hr * (Ccu * η + γ₀) ≤ KD * (Ccu + 1) * (hr * (η + γ₀)) := by
      have := mul_le_mul_of_nonneg_left hsum (mul_nonneg hKD hr0.le)
      nlinarith only [this]
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), lt_div_iff₀ (by positivity)]
    have h3 : K * (hr * (η + γ₀)) = 16 * (Pn + 1) * (KD * (Ccu + 1) * (hr * (η + γ₀))) := by rw [hKdef]; ring
    nlinarith only [h, h2, h3, hc₂₀F, hmn0, hPn, hKD]
  have hKr2 : KD * (Ccu * η + γ₀) < Cdε / 2 / (Pn + 1) / 4 := by
    have h := (mul_le_mul_of_nonneg_right (by rw [hCctdef]; linarith only [t1, t2] : K / Cdε ≤ Cct) hαγ.le).trans hC1
    rw [div_mul_eq_mul_div, div_le_one hCdε] at h
    have h2 : KD * (Ccu * η + γ₀) ≤ KD * (Ccu + 1) * (η + γ₀) := by
      have := mul_le_mul_of_nonneg_left hsum hKD
      nlinarith only [this]
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4), lt_div_iff₀ (by positivity)]
    have h3 : K * (η + γ₀) = 16 * (Pn + 1) * (KD * (Ccu + 1) * (η + γ₀)) := by rw [hKdef]; ring
    nlinarith only [h, h2, h3, hCdε, hPn, hKD]
  -- the setting
  obtain ⟨hΘC, hΘK, hBsζ, hBo0⟩ := hSet S Q hSL hSame hϱ hM h10 hM6 n hn hn1 k c hα₀' hα₁'
    (hsm.trans (min_le_left _ _)) C₁₇ g hgw hC₁₇ h16 hdec _ U A' hq hh1 hh2 hgauge H η hH
  have hBs := hBsζ cζ ζ hcζ hζ
  rw [← hCcudef] at hBs
  have hBo := hBo0.of_le (show Ccu0 * η ≤ Ccu * η by
    rw [hCcudef]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hCcu0, hcζ]) hη.le)
  have hhl : ∀ μ x, g.h (cubeMkPair n k A' U J) U A' μ x ∈ G.lieC := g.lie _ U A' hq
  have hHs : sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η := hH.sup
  obtain ⟨-, hδl, hAl, -, -, -⟩ := cube_fields hG hnk k hζ hΘC hΘK hHl hHs hM6 hjn
  rw [hββ] at hBs hBo
  -- the laws of the gauge of the cube
  have hlaw := hTC c₁ hc₁ le_rfl S Q hSL hSame hϱ hM h10 n hn k hα₀' hα₁' (hsm.trans (min_le_right _ _)) g _ U A' u
    U' A'' hu hq hq'
  obtain ⟨-, -, -, -, -, hhlaw⟩ := g.cov _ U A' u U' A'' hu hq hq'
  have hh' : g.h (gaugePair S u (cubeMkPair n k A' U J)) U' A'' =
      AdF1 (fun _ => u (baseSite S n k)) (g.h (cubeMkPair n k A' U J) U A') :=
    funext fun μ' => funext fun y => hhlaw μ' y
  have hsub := cube4_sub_cube0 S hnk k
  have hζs : ∀ x, ζ x ≠ 0 → S.ef x ∈ cube0 S n k := fun x hx =>
    hsub (hζ.deep x hx (S.ef x) (by rw [dist_self]; positivity))
  have hζo : ∀ x, outerZeta S n k x ≠ 0 → S.ef x ∈ cube0 S n k := fun x hx =>
    hsub (outerZeta_deep S hnk hM6 k hx (S.ef x) (by rw [dist_self]; positivity))
  rw [hh', cubeFieldA_conj S k _ _ u _ hlaw (outerZeta S n k) hζo H,
    cubeFieldA_conj S k _ _ u _ hlaw ζ hζs H]
  -- the zone of `□₀` and the function of the term
  have h0j := cube0_isCubeUnion_lower S hn k hj1 (by omega)
  obtain ⟨hcol0, hRM0, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj h0j
  have hs := gridSide_pos S S.mM n
  have hfar0 : ∀ z' ∈ actSet S j z, ∀ w ∉ cube0 S n k, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z' w := fun z' hz' w hw => by
    have hball := near_ball_cube4 S hn k (hX3 hz') (p := z') (r := gridSide S (S.L ^ S.mM) n / 2)
      (by rw [dist_self]; linarith only [hs])
    by_contra hlt
    push Not at hlt
    exact hw (hsub (hball w (by rw [dist_comm]; exact hlt.le)))
  obtain ⟨-, -, -, -, hlast⟩ := hBF S Q hSL hSame hϱ hM hβd hnk hj1 hjn h0j c' z hfar0 hα₀ hα₁ hα₀a hα₁a
  obtain ⟨hhol2, -⟩ := hlast hMc
  have hinv := hIT S Q hSL hSame hϱ hM hj1 hj h0j c' (hBase S.L j z) (corner_of_far S z hfar0)
  have e_Cd : Q.P.C_d = P₀.C_d := hSame.2.2.2.2.2.2.1
  have e_Cd' : Q.P.C_d' = P₀.C_d' := hSame.2.2.2.2.2.2.2.1
  have e_aV1' : Q.P.aV1' = P₀.aV1' := hSame.2.2.2.2.2.2.2.2.2.1
  have hCdQ : Q.P.C_d * cubeEps S Q = Cdε := by rw [hCdεd]; unfold cubeEps; rw [e_Cd, e_aV1', e_Cd']
  have hr₁ : 0 < 2 * c₂₀F * min α₀ α₁ := by positivity
  have hr₂ : 0 < Cdε / 2 := by positivity
  rw [hCdQ] at hinv
  set r₀ := min (min rI Cdε) (min (2 * c₂₀F * min α₀ α₁) (Cdε / 2)) with hr₀def
  have hr₀ : 0 < r₀ := lt_min (lt_min hrI hCdε) (lt_min hr₁ hr₂)
  refine boxInt_conj_two_good hGc hG Q (cube0 S n k) hj hcol0 hRM0
    (nearBonds (zoneT S Q (cube0 S n k) j hj) (actSet S j z) (gridSide S (S.L ^ S.mM) n / 2)) _ hr₁ hr₂
    (fun B h1 h2 => (hhol2 B h1 (by rw [hCdQ]; linarith only [h2])).1) hr₀ ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
    (fun B hBr hB g' hg' => inv_conj_real hinv B hBr (hB.trans_le (min_le_left _ _)) hg') _ hgood _ _ _
    (fun t ht => ?_)
  obtain ⟨f1, f2, f3, fl⟩ := scaled_field S hG (cube0 S n k) n β _ hα₂.le hBo.sup hBo.grad hBo.holder hAl ht.1 ht.2
  obtain ⟨hd, hBl, hδl', hBn, hBr⟩ := hND S Q hSL hSame hϱ hM hn k hj1 hjn hX3 hδM _ _ _ fl hδl hhl hα₂ hγ₀ hcD f1 f2 f3
    hBs.sup hBs.grad hBs.holder hland hh1
  refine ⟨hd, hBl, hδl', hBr.trans_lt ?_, hBn.trans_lt hKr2⟩
  rw [← hrdef]
  linarith only [hKr1]

end RetainedSmallField
end CoreLean

end
