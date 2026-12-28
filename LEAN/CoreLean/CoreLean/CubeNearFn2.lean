module

public import CoreLean.CubeNear3
public import CoreLean.NearPartSpace
public import CoreLean.CubeNearFn1

@[expose] public section

/-! # `lem:cube-terms`(iv): the near function

BALABAN_CORE.tex (`959793639893`), `lem:cube-terms`(iv): "with the sum of the numbers `𝗇_𝖥` over the terms of
`eq:near-function`, those of the action multiplied by `−β_j`,
`N_{□,j} ≔ ∫₀¹ DΦ_□(B(𝐀_t))[DB(𝐀_t)[δ𝐀]] dt = Σ𝗇_𝖥`,
`|N_{□,j}| ⩽ C_ct(1 + C₂₀/𝗆)⁶M^{p_ns}E₀ηh^{β_d}`", with the proof: "Lemma `lem:near-part-space`, with `𝐀₀ ≔ 𝐀₁`, so that
`t𝐀₀ = 𝐀_t`, and `α'₂ = α₂`, gives the bound; and `Φ_□` is by `eq:near-function` the sum of the functions
`𝖥̃^{□₀}` of its terms, with the factors `−β_j` of the action terms, on a neighbourhood of each `B(𝐀_t)`, which gives the
identity."

`cube_near_function`: in the setting of `near_part_space` (whose action coefficient is `Nβ_j`), with the condition on
`M` of `near_term_point` and `1 ⩽ (δ/4)M`: the integral `N_{□,j}` (with the data `B = B^{□₀}` and `projL`) is the sum of
the numbers `boxInt` of the terms `𝐄(X, ·, z)`, `(X, z) ∈ nfPairs`, and of `−Nβ_j` times those of the action terms
`A(h_z, ·)`, `z ∈ zBox`; and it obeys the bound of `near_part_space`. The derivative of the finite sum `Φ_□` is the sum
of the derivatives, each term being analytic at `B(t𝐀₀)` (`near_term_point`, `near_term_point_action`, the sets of the
terms in `□^{∼3}`: `cube2_sub_cube3`, `actSet_sub_cube3`); the integrands are integrable
(`boxInt_intervalIntegrable`).
* `cube_near_function`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge BlockFormDirichlet RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:cube-terms`(iv)** (see the module documentation). -/
theorem cube_near_function (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) {a₆p C₂₀p δp Ct Cs : ℝ} (ha₆p : 0 < a₆p) (hC₂₀p : 0 < C₂₀p) (hδp : 0 < δp)
    (hCt : 0 < Ct) (hCs : 1 ≤ Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ a₆p C₂₀p δp Ct)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ (Cns : ℝ) (pns : ℕ) (a₆ C₂₀ CM : ℝ), 0 < Cns ∧ 0 < a₆ ∧ 0 < C₂₀ ∧ 0 < CM ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
    2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n)
      (c : ZoneChart S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))
      (c_u : ZoneChart S Q univ j (hjn.trans (Nat.le_of_succ_le hn))),
      Cns ≤ (S.L : ℝ) ^ S.mM → 1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
    ∀ (_ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT),
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → 0 < E₀ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ) (βj ℓr : ℝ),
      Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs S Q (hjn.trans (Nat.le_of_succ_le hn)) c_u T βj ℓr →
      32 * (ngR S n j * sp S.L S.k j) ≤ ℓr →
    ∀ (h A₀ δA : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A₀ μ x ∈ G.lieC) → (∀ μ x, δA μ x ∈ G.lieC) →
      (∀ μ x, h μ x ∈ G.lieC) →
    ∀ {α₂ α₂' γ : ℝ}, 0 < α₂' → α₂' ≤ α₂ → 0 ≤ γ →
      sp S.L S.k n * sup1On S (cube0 S n k) A₀ ≤ α₂ →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) A₀ ≤ α₂ →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β A₀ ≤ α₂ →
      sp S.L S.k n * sup1On S (cube0 S n k) δA ≤ α₂' →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) δA ≤ α₂' →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β δA ≤ α₂' →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ →
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) h ≤ γ →
      sp S.L S.k (n + 1) ^ 2 * holderGradOn S (cube4 S n k) (n + 1) (fun _ _ => 1) β h ≤ γ →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ γ →
      (∀ μ x, 2 / 3 * stepSide S n < ‖S.ef x - cornerPt S n k‖ → δA μ x = 0) →
      Cns * (α₂ + γ) ≤ 1 → Cns * (sp S.L S.k j / sp S.L S.k n) * (α₂ + γ) ≤ min α₀ α₁ →
      (∫ t in (0 : ℝ)..1, fderiv ℂ (nearFunction c T.E ((N : ℝ) * βj))
          (projL hG (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h ((t : ℂ) • A₀)))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h) ((t : ℂ) • A₀) δA))) =
        ∑ p : {p // p ∈ nfPairs S (hjn.trans (Nat.le_of_succ_le hn)) n k},
          boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm c T.E p.1.1 p.1.2) h A₀ δA +
        ∑ z : {z // z ∈ zBox S n k j}, -(((N : ℝ) * βj : ℝ) : ℂ) *
          boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn))
            (fun B => actionW (hBase S.L j z.1) (zoneE c (dataL hG _ B))) h A₀ δA ∧
      ‖∫ t in (0 : ℝ)..1, fderiv ℂ (nearFunction c T.E ((N : ℝ) * βj))
          (projL hG (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h ((t : ℂ) • A₀)))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) h) ((t : ℂ) • A₀) δA))‖ ≤
        Cns * (1 + C₂₀ / min α₀ α₁) ^ 6 * ((S.L : ℝ) ^ S.mM) ^ pns * E₀ * α₂' *
          (sp S.L S.k j / sp S.L S.k n) ^ β := by
  classical
  obtain ⟨Cns₀, pns, a₆₀, C₂₀, hCns₀, ha₆₀, hC₂₀, hNPS⟩ :=
    near_part_space G hG hGc hconn R₀ P₀ hP₀ hsimple ha₆p hC₂₀p hδp hCt hCs hPol β hβ0 hβ1
  obtain ⟨aP, CnP, CMP, haP, hCnP, hCMP, hNP⟩ := near_term_point G hG hGc hconn R₀ P₀ hP₀ β
  obtain ⟨aA, c₁₅A, CnA, CMA, haA, hc₁₅A, hCnA, hCMA, hNA⟩ := near_term_point_action G hG hGc hconn R₀ P₀ hP₀ β
  obtain ⟨c₁N, hc₁N, hJN⟩ := nearB_joint_analytic G hG hGc R₀
  refine ⟨Cns₀ + CnP + CnA + 1 / c₁N, pns, min a₆₀ (min aP aA), C₂₀, C₂₀ + CMP + CMA, by positivity,
    lt_min ha₆₀ (lt_min haP haA), hC₂₀, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn c c_u hCns hδM hℓ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a hE₀ hκ hCM T βj ℓr
    hRef hℓr h A₀ δA hA₀l hδl hhl α₂ α₂' γ hα₂' hα₂'α₂ hγ hA1 hA2 hA3 hd1 hd2 hd3 hh1 hh2 hh3 hland hδsupp hs1 hs2
  set Cns := Cns₀ + CnP + CnA + 1 / c₁N with hCnsdef
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hj : j ≤ S.k := hjn.trans hnk
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hα₂ : 0 < α₂ := hα₂'.trans_le hα₂'α₂
  have hαγ : 0 < α₂ + γ := by positivity
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have t1 : 0 ≤ CnP := hCnP.le
  have t2 : 0 ≤ CnA := hCnA.le
  have t3 : 0 ≤ 1 / c₁N := by positivity
  -- the conditions of the parts
  have hle : ∀ {x : ℝ}, 0 ≤ x → x ≤ Cns → x * (α₂ + γ) ≤ 1 ∧
      x * (sp S.L S.k j / sp S.L S.k n) * (α₂ + γ) ≤ min α₀ α₁ := fun {x} hx h1 =>
    ⟨(mul_le_mul_of_nonneg_right h1 hαγ.le).trans hs1, by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ sp S.L S.k j / sp S.L S.k n * (α₂ + γ))
      nlinarith only [this, hs2]⟩
  have hC0 := hle hCns₀.le (by rw [hCnsdef]; linarith only [t1, t2, t3])
  have hCP := hle t1 (by rw [hCnsdef]; linarith only [hCns₀.le, t2, t3])
  have hCA := hle t2 (by rw [hCnsdef]; linarith only [hCns₀.le, t1, t3])
  have hc1N : α₂ + γ ≤ c₁N := by
    have h3 := (hle t3 (by rw [hCnsdef]; linarith only [hCns₀.le, t1, t2])).1
    rw [one_div_mul_eq_div, div_le_one hc₁N] at h3
    exact h3
  have hM0 : C₂₀ * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ := by
    have := Real.exp_pos (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM)
    nlinarith only [hCM, this, hCMP, hCMA]
  have hMP : CMP * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ := by
    have := Real.exp_pos (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM)
    nlinarith only [hCM, this, hC₂₀, hCMA]
  have hMA : CMA * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ := by
    have := Real.exp_pos (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM)
    nlinarith only [hCM, this, hC₂₀, hCMP]
  -- `lem:near-part-space`
  obtain ⟨hpoint, hbound⟩ := hNPS S Q hSL hSame hϱ hM hβd hn k hj1 hjn c c_u
    (by have h0 := hCns; rw [hCnsdef] at h0; linarith only [h0, t1, t2, t3]) hℓ hα₀ hα₁ (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) hE₀ hκ hM0 T βj ℓr hRef hℓr
    h A₀ δA hA₀l hδl hhl hα₂' hα₂'α₂ hγ hA1 hA2 hA3 hd1 hd2 hd3 hh1 hh2 hh3 hland hδsupp hC0.1 hC0.2
  -- the setting of `nearB_joint_analytic`
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, -, -, -⟩ := hP₀'
  have hR₂2 : 2 ≤ Q.P.R₂ := by
    rw [e_R₂]; exact le_trans (by norm_num) (le_trans (Nat.le_add_left 6 _) hR₂)
  obtain ⟨-, -, -, -, -, hmT, -⟩ := near_setting_facts R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
  have hd1' := hd1.trans hα₂'α₂
  have hd2' := hd2.trans hα₂'α₂
  have hd3' := hd3.trans hα₂'α₂
  have hvac : ∀ (Y : Set (Tor (ellT S.L S.mT))) μ x, (∃ y ∈ Y, dist (S.ef x) y < 0) → δA μ x = 0 :=
    fun Y μ x ⟨y, _, hy⟩ => absurd hy (not_lt.2 dist_nonneg)
  -- the terms are analytic along `t𝐀₀`
  have hfac : ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        boxB Q (cube0 S n k) j hj p.1 p.2) (h, (t : ℂ) • A₀) ∧
      (∀ p ∈ nfPairs S hj n k, AnalyticAt ℂ (nearTerm c T.E p.1 p.2)
        (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₀)))) ∧
      (∀ z ∈ zBox S n k j, AnalyticAt ℂ (fun B => actionW (hBase S.L j z) (zoneE c (dataL hG _ B)))
        (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₀)))) := fun t ht => by
    obtain ⟨f1, f2, f3, fl⟩ := scaled_field S hG (cube0 S n k) n β A₀ hα₂.le hA1 hA2 hA3 hA₀l ht.1 ht.2
    refine ⟨hJN S Q hSL hR₂2 hM hϱ hmT n hn k j hj hjn h _ fl hhl hα₂ hγ hc1N hland f1, fun p hp => ?_,
      fun z hz => ?_⟩
    · rw [mem_nfPairs] at hp
      obtain ⟨⟨hXl, hX2⟩, hzT, hzX⟩ := hp
      exact (hNP S Q hSL hSame hϱ hM hβd hn k hj1 hjn c hXl (hX2.trans (cube2_sub_cube3 S n k)) hα₀ hα₁
        (hα₀a.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (hα₁a.trans ((min_le_right _ _).trans (min_le_left _ _))) T p.2 ⟨hzT, hzX⟩ hMP hδM h _ δA fl hδl hhl hα₂ hγ
        f1 f2 f3 hd1' hd2' hd3' hland hh1 hCP.1 hCP.2 0 (hvac _)).1
    · exact (hNA S Q hSL hSame hϱ hM hβd hn k hj1 hjn c z (actSet_sub_cube3 S Q hM hn k hjn hz) hα₀ hα₁
        (hα₀a.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (hα₁a.trans ((min_le_right _ _).trans (min_le_right _ _))) hMA hδM h _ δA fl hδl hhl hα₂ hγ
        f1 f2 f3 hd1' hd2' hd3' hland hh1 hCA.1 hCA.2 0 (hvac _)).1
  have hW : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i : NFIdx S hj n k, AnalyticAt ℂ (nfW c T.E ((N : ℝ) * βj) i)
      (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₀))) := fun t ht i => by
    rcases i with ⟨p, hp⟩ | ⟨z, hz⟩
    · exact (hfac t ht).2.1 p hp
    · exact analyticAt_const.mul ((hfac t ht).2.2 z hz)
  refine ⟨?_, ?_⟩
  · -- the identity
    have hsum : ∀ t ∈ uIcc (0 : ℝ) 1, fderiv ℂ (nearFunction c T.E ((N : ℝ) * βj))
          (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₀)))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j hj h) ((t : ℂ) • A₀) δA)) =
        ∑ i, fderiv ℂ (nfW c T.E ((N : ℝ) * βj) i) (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₀)))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j hj h) ((t : ℂ) • A₀) δA)) := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      have e : nearFunction c T.E ((N : ℝ) * βj) = fun B => ∑ i, nfW c T.E ((N : ℝ) * βj) i B := rfl
      rw [e, fderiv_fun_sum (fun i _ => (hW t ht i).differentiableAt), ContinuousLinearMap.sum_apply]
    rw [intervalIntegral.integral_congr hsum, intervalIntegral.integral_finsetSum fun i _ =>
      boxInt_intervalIntegrable Q (cube0 S n k) hj (nfW c T.E ((N : ℝ) * βj) i) h A₀ δA (fun t ht => (hfac t ht).1)
        (fun t ht => hW t ht i), Fintype.sum_sum_type]
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    have hc : ∀ t ∈ uIcc (0 : ℝ) 1, fderiv ℂ (nfW c T.E ((N : ℝ) * βj) (Sum.inr z))
          (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₀)))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j hj h) ((t : ℂ) • A₀) δA)) =
        -(((N : ℝ) * βj : ℝ) : ℂ) * fderiv ℂ (fun B => actionW (hBase S.L j z.1) (zoneE c (dataL hG _ B)))
          (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₀)))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j hj h) ((t : ℂ) • A₀) δA)) := fun t ht => by
      rw [uIcc_of_le zero_le_one] at ht
      show fderiv ℂ (fun B => -(((N : ℝ) * βj : ℝ) : ℂ) * actionW (hBase S.L j z.1) (zoneE c (dataL hG _ B))) _ _ = _
      rw [fderiv_const_mul ((hfac t ht).2.2 z.1 z.2).differentiableAt, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_const_mul]
    rfl
  · -- the bound
    have heq : (∫ t in (0 : ℝ)..1, fderiv ℂ (nearFunction c T.E ((N : ℝ) * βj))
          (projL hG (boxB Q (cube0 S n k) j hj h ((t : ℂ) • A₀)))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j hj h) ((t : ℂ) • A₀) δA))) =
        ∫ t in (0 : ℝ)..1, fderiv ℂ (nearFunction c T.E ((N : ℝ) * βj))
          (liftGc hG (nearB Q n k j hj h ((t : ℂ) • A₀)))
          (liftGc hG (fderiv ℂ (nearB Q n k j hj h) ((t : ℂ) • A₀) δA)) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht
        obtain ⟨hm1, hm2, -, -⟩ := hpoint t ht.1 ht.2
        rw [liftGc_eq_projL hG _ hm1, liftGc_eq_projL hG _ hm2]
        rfl
    rw [heq]
    refine hbound.trans ?_
    have hCC : Cns₀ ≤ Cns := by rw [hCnsdef]; linarith only [t1, t2, t3]
    have hX : 0 ≤ (1 + C₂₀ / min α₀ α₁) ^ 6 * ((S.L : ℝ) ^ S.mM) ^ pns * E₀ * α₂' *
        (sp S.L S.k j / sp S.L S.k n) ^ β := by
      have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ sp S.L S.k j / sp S.L S.k n) β
      positivity
    have e1 : Cns₀ * (1 + C₂₀ / min α₀ α₁) ^ 6 * ((S.L : ℝ) ^ S.mM) ^ pns * E₀ * α₂' *
        (sp S.L S.k j / sp S.L S.k n) ^ β = Cns₀ * ((1 + C₂₀ / min α₀ α₁) ^ 6 * ((S.L : ℝ) ^ S.mM) ^ pns * E₀ * α₂' *
        (sp S.L S.k j / sp S.L S.k n) ^ β) := by ring
    have e2 : Cns * (1 + C₂₀ / min α₀ α₁) ^ 6 * ((S.L : ℝ) ^ S.mM) ^ pns * E₀ * α₂' *
        (sp S.L S.k j / sp S.L S.k n) ^ β = Cns * ((1 + C₂₀ / min α₀ α₁) ^ 6 * ((S.L : ℝ) ^ S.mM) ^ pns * E₀ * α₂' *
        (sp S.L S.k j / sp S.L S.k n) ^ β) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hCC hX

end RetainedSmallField
end CoreLean

end
