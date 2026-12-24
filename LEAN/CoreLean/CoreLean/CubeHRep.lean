module

public import CoreLean.CubeIdentityRep

@[expose] public section

/-! # `prop:cube-gauge`, CG10c: `X`, `B''` and `𝔥` at a representative

Proof of `prop:cube-gauge`, "The gauge of contours" and "The data and the form", at a representative of
`𝔘^c_{n+1}(□₀; α'₀, α'₁)` with `M(α'₀ + α'₁) ≤ c₁₁`:
* `X = (ia₀)^{−1}log 𝐔^u` has values in `𝔤^c` (in `𝔤` at a gauge field) (`cubeX_mem`, with `a₀‖A'‖ < a₀ρ/a_{n+1}`), and
  `a_{n+1}‖X‖ ≤ (768√N/L)Mα'₀` (`cube_base_field`, eq:contour-field);
* the deviation `B''` of `e^{ia₀X}` from the trivial data has values in `𝔤^c` (in `𝔤` at a gauge field) and
  `‖B''‖ ≤ K₂L·(768√N/L)Mα'₀ = 768√NK₂·Mα'₀ < C_dε_□` (`cube_dev_explicit` at the trivial base, for every
  `c₁ > (768√N/L)Mα'₀`);
* `𝔥 = 𝒜_{B''}` has values in `𝔤^c` and `‖𝔥‖_{∞,*} ≤ C_mm‖B''‖` in the units of the minimal sequence of `□₀` (the clause
  `move` of the cube chart, as in `chart_field_bound`), the norm taken in `T_□` at the trivial configuration.
* the deviation is defined, the data of the moves are analytic at `X`, and `‖𝐔^u(b) − id‖ < 1` on the bonds of `T_□`
  (`cube_base_dev`), the hypotheses of the analyticity in `A'`.
* `cube_h_rep`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

open Classical in
/-- **`X`, `B''` and `𝔥` at a representative.** -/
theorem cube_h_rep (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ CB : ℝ, 0 < c₀ ∧ 0 ≤ CB ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      (∀ b, CubeChart.X Q n hn k q b ∈ G.lieC) ∧
      ((∀ b, A' b ∈ G.lie) → ∀ b, CubeChart.X Q n hn k q b ∈ G.lie) ∧
      (∀ cb, CubeChart.B Q n hn k q cb ∈ G.lieC) ∧
      ((∀ b, A' b ∈ G.lie) → ∀ cb, CubeChart.B Q n hn k q cb ∈ G.lie) ∧
      ‖CubeChart.B Q n hn k q‖ ≤ CB * ((S.L : ℝ) ^ S.mM * α₀) ∧
      ‖CubeChart.B Q n hn k q‖ < Q.P.C_d * cubeEps S Q ∧
      (∀ μ y, c.h q μ y ∈ G.lieC) ∧
      landauFieldNorm (S := cubeT S Q n hn k) RelativeAverage.oneC (fun _ => 1) (c.h q) ≤
        Q.P.Cmm * ‖CubeChart.B Q n hn k q‖ ∧
      SupportDeviationDefined hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k)
        (supportMove (cubeOne S Q n hn k) (CubeChart.X Q n hn k q)) ∧
      (∀ cb : LBond (cubeT S Q n hn k), AnalyticAt ℂ
        (fun A'' : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) → Mat =>
          ((layerData (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
            (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (supportMove (cubeOne S Q n hn k) A'')) cb : Matˣ) : Mat)) (CubeChart.X Q n hn k q)) ∧
      (∀ b : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k),
        ‖(((pairConfig S q).gauge (cubeU S n k q) b.val.1 b.val.2 : GLN) : Mat) - 1‖ < 1) := by
  obtain ⟨rG, hrG0, -, hXmem⟩ := cubeX_mem G hGc
  obtain ⟨cD, K, hcD, hK, hDev⟩ := cube_dev_explicit G hG hGc R₀ P₀ hP₀
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = P₀.C_d * (P₀.aV1' / P₀.C_d') := ⟨_, rfl⟩
  have hε : 0 < ε := by
    rw [hεd]; exact mul_pos (lt_of_lt_of_le one_pos P₀.one_le_C_d) (div_pos P₀.aV1'_pos P₀.C_d'_pos)
  have hL1 : (1 : ℝ) ≤ R₀.L := by exact_mod_cast R₀.Lpos
  obtain ⟨cs, hcs, hSm⟩ := cube_smallness N hL1 hcD hrG0 hε hK
  obtain ⟨s, hsd⟩ : ∃ s, s = Real.sqrt N := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hsd ▸ Real.sqrt_nonneg _
  obtain ⟨E, hEd⟩ : ∃ E : ℝ, E = 768 * s + 1 := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hEd]; linarith only [hs0]
  refine ⟨min cs (min (cD / (2 * E)) (ε / (2 * (K + 1) * E))), K * (768 * s),
    lt_min hcs (lt_min (by positivity) (by positivity)), by positivity, ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM h10 n hn k c α₀ α₁ hα₀ hα₁ hsm q U A' hq
  have hcc : c₁₁ ≤ cs := hc₁₁₀.trans (min_le_left _ _)
  have hcD' : c₁₁ ≤ cD / (2 * E) := hc₁₁₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hce' : c₁₁ ≤ ε / (2 * (K + 1) * E) := hc₁₁₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hLL : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hεQ : Q.P.C_d * cubeEps S Q = ε := by
    rw [hεd]; unfold cubeEps
    rw [hSame.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.2.2.1]
  have hqe : q = cubeMkPair n k A' U q.2 := Prod.ext (funext hq.rep) rfl
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have ha := a0_pos S
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := lt_of_lt_of_le one_pos hM1
  have hr0 : 0 < a0 S / sp S.L S.k (n + 1) := div_pos ha hsp
  have hr1 : a0 S / sp S.L S.k (n + 1) ≤ 1 := by
    rw [div_le_one hsp]
    unfold sp a0
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (n + 1) := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have h2 := eta_pos (k := S.k) S.Lpos
    nlinarith only [h1, h2]
  have hℓr := (side_ratio S n).trans (congrArg (fun t : ℝ => 12 * (S.L : ℝ) ^ S.mM / t) hLL)
  obtain ⟨hρα, hρ0, -, hMα₀, -, -, -, -, -, h6, h7, h8, h9, -⟩ :=
    hSm c₁₁ hc₁₁ hcc (ℓ := 2 * (6 * S.L ^ (S.mM + n))) hM1 hr0 hr1 hℓr hα₀ hα₁ hsm
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = 2 * α₁ + c₁₁ / (S.L : ℝ) ^ S.mM := ⟨_, rfl⟩
  rw [← hρd] at hρα hρ0 h6 h7 h8 h9
  have e1 : a0 S * ρ / sp S.L S.k (n + 1) = a0 S / sp S.L S.k (n + 1) * ρ := by ring
  -- the bonds of `A'`
  have bondA : ∀ b : XBonds S (cube0 S n k), sp S.L S.k (n + 1) * ‖A' b‖ ≤ α₁ := fun b => by
    have h1 : ‖formValue S (cube0 S n k) A' b.val.1 b.val.2‖ ≤
        sup1On S (cube0 S n k) (formValue S (cube0 S n k) A') :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) =>
        q.2 ∈ bondsOf (fineSet S (cube0 S n k)) q.1) (f := fun q => ‖formValue S (cube0 S n k) A' q.1 q.2‖)
        (a := b.val) b.2
    rw [formValue_on S A' b.2] at h1
    exact (mul_le_mul_of_nonneg_left h1 hsp.le).trans hq.form_sup
  have hcrude : ∀ b, a0 S * ‖A' b‖ < a0 S * ρ / sp S.L S.k (n + 1) := fun b => by
    have h1 : ‖A' b‖ < ρ / sp S.L S.k (n + 1) := by
      rw [lt_div_iff₀ hsp, mul_comm]; exact lt_of_le_of_lt (bondA b) hρα
    calc a0 S * ‖A' b‖ < a0 S * (ρ / sp S.L S.k (n + 1)) := mul_lt_mul_of_pos_left h1 ha
      _ = a0 S * ρ / sp S.L S.k (n + 1) := by ring
  -- `X` with values in `𝔤^c`
  have hXm := fun (b : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)) =>
    hXmem hn h10 k hq.real_mem hα₀ hq.real_plaq q.2 (by rw [e1]; positivity) (by rw [e1]; exact h8)
      (by rw [e1]; exact h6) (by rw [e1]; exact h9) b.2 A' hcrude
  have hXl : ∀ b, CubeChart.X Q n hn k q b ∈ G.lieC := fun b => by
    rw [hqe]; exact (hXm b).1 hq.form_mem
  have hXr : (∀ b, A' b ∈ G.lie) → ∀ b, CubeChart.X Q n hn k q b ∈ G.lie := fun hr b => by
    rw [hqe]; exact (hXm b).2 hr
  -- the size of `X`
  have hexp : 8 * (((2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ) * (a0 S / sp S.L S.k (n + 1) * ρ) ≤ Real.log 2 := by
    rw [← Real.exp_nat_mul] at h6
    have := (Real.exp_le_exp.1 (h6.trans (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm.le))
    push_cast at this ⊢
    linarith only [this]
  have hsmall₁ : 8 * (((2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ) * (α₁ * a0 S / sp S.L S.k (n + 1)) ≤
      Real.log 2 := by
    have hℓ0 : (0 : ℝ) ≤ (((2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ) := Nat.cast_nonneg _
    have : α₁ * a0 S / sp S.L S.k (n + 1) ≤ a0 S / sp S.L S.k (n + 1) * ρ := by
      rw [show α₁ * a0 S / sp S.L S.k (n + 1) = a0 S / sp S.L S.k (n + 1) * α₁ by ring]
      exact mul_le_mul_of_nonneg_left hρα.le hr0.le
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans hexp
  have hsmall₀ : 24 * (((2 * (6 * S.L ^ (S.mM + n))) : ℕ) : ℝ) *
      (Real.sqrt N * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2)) ≤ 1 / 2 := by
    refine le_trans ?_ h7
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : 0 ≤ 10 * ρ * (a0 S / sp S.L S.k (n + 1)) ^ 2 := by positivity
    nlinarith only [this]
  obtain ⟨cB, hcBd⟩ : ∃ cB : ℝ, cB = 768 * Real.sqrt N / S.L * (S.L : ℝ) ^ S.mM * α₀ := ⟨_, rfl⟩
  have hXb : ∀ b : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k),
      sp S.L S.k (n + 1) * ‖CubeChart.X Q n hn k q b‖ ≤ cB := fun b => by
    rw [hcBd]; exact (cube_base_field hn h10 k hq hα₀ hsmall₁ hsmall₀ b.2).2
  have hLcB : (S.L : ℝ) * cB = 768 * s * ((S.L : ℝ) ^ S.mM * α₀) := by
    rw [hcBd, hsd]; field_simp
  have hMα₀' : (S.L : ℝ) ^ S.mM * α₀ ≤ c₁₁ := hMα₀
  -- the deviation at the trivial base, for every `c₁ > cB`
  have hOneG : LatticeKappa.IsGField G (fun _ _ => (1 : GLN) : Config N (SequenceAverages.N0 S)) :=
    fun _ _ => G.carrier.one_mem
  have hPlOne : ∀ μ ν y, μ ≠ ν → PlaqIn (fineSet S (cube0 S n k)) μ ν y →
      hs ((plaq (fun _ _ => (1 : GLN) : Config N (SequenceAverages.N0 S)) μ ν y : Mat) - 1) ≤
        0 * (a0 S / sp S.L S.k (n + 1)) ^ 2 := fun μ ν y _ _ => by
    rw [plaq_one, Units.val_one, sub_self, zero_mul, CoreLean.SupportCont.hs_zero]
  have hcDE : E * c₁₁ ≤ cD / 2 := by
    have h := mul_le_mul_of_nonneg_left hcD' (by linarith : (0 : ℝ) ≤ E)
    rw [show E * (cD / (2 * E)) = cD / 2 by field_simp] at h; exact h
  have hεE : 2 * (K + 1) * E * c₁₁ ≤ ε := by
    have h := mul_le_mul_of_nonneg_left hce' (by positivity : (0 : ℝ) ≤ 2 * (K + 1) * E)
    rwa [mul_div_cancel₀ _ (by positivity)] at h
  have hLcB' : (S.L : ℝ) * cB ≤ (E - 1) * c₁₁ := by
    rw [hLcB, hEd]; nlinarith only [hMα₀', hs0]
  have hdev : ∀ t : ℝ, 0 < t → t ≤ c₁₁ → _ := fun t ht htc =>
    hDev S Q hSL hSame hϱ hM n hn k (fun _ _ => 1) hOneG 0 (cB + t / S.L) le_rfl (by
        have : 0 ≤ cB := by rw [hcBd]; positivity
        positivity) (by rw [mul_zero]; exact hcD.le) (by
        rw [mul_add, mul_div_cancel₀ _ hL0.ne']
        nlinarith only [hLcB', hcDE, htc, hE1, hc₁₁]) hPlOne
      (CubeChart.X Q n hn k q) hXl (fun b => (hXb b).trans (by
        have : 0 < t / S.L := by positivity
        linarith only [this]))
  have hdev1 := hdev c₁₁ hc₁₁ le_rfl
  -- the bound of `B''`, letting `t → 0`
  have hBn : ‖CubeChart.B Q n hn k q‖ ≤ K * (768 * s) * ((S.L : ℝ) ^ S.mM * α₀) := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨t, htd⟩ : ∃ t : ℝ, t = min c₁₁ (δ / (K + 1)) := ⟨_, rfl⟩
    have ht : 0 < t := by rw [htd]; exact lt_min hc₁₁ (by positivity)
    have htc : t ≤ c₁₁ := by rw [htd]; exact min_le_left _ _
    have htδ : t ≤ δ / (K + 1) := by rw [htd]; exact min_le_right _ _
    have h := (hdev t ht htc).2.1
    have e : K * ((S.L : ℝ) * (cB + t / S.L)) = K * (768 * s) * ((S.L : ℝ) ^ S.mM * α₀) + K * t := by
      rw [mul_add, mul_div_cancel₀ _ hL0.ne', hLcB]; ring
    have hKt : K * t ≤ δ := by
      have := mul_le_mul_of_nonneg_left htδ hK
      rw [show K * (δ / (K + 1)) = δ * (K / (K + 1)) by ring] at this
      have hk1 : K / (K + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
      nlinarith only [this, hk1, hδ]
    change ‖supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k)
      (supportMove (cubeOne S Q n hn k) (CubeChart.X Q n hn k q))‖ ≤ _
    exact h.trans (by rw [e]; linarith only [hKt])
  have hBl : ∀ cb, CubeChart.B Q n hn k q cb ∈ G.lieC := hdev1.2.2.1
  have hBr : (∀ b, A' b ∈ G.lie) → ∀ cb, CubeChart.B Q n hn k q cb ∈ G.lie := fun hr =>
    hdev1.2.2.2.2 (hXr hr)
  have hBε : ‖CubeChart.B Q n hn k q‖ < Q.P.C_d * cubeEps S Q := by
    rw [hεQ]
    have h1 : K * (768 * s) * ((S.L : ℝ) ^ S.mM * α₀) ≤ K * (E * c₁₁) := by
      have : 768 * s * ((S.L : ℝ) ^ S.mM * α₀) ≤ E * c₁₁ := by
        rw [hEd]; nlinarith only [hMα₀', hs0, hc₁₁]
      calc K * (768 * s) * ((S.L : ℝ) ^ S.mM * α₀) = K * (768 * s * ((S.L : ℝ) ^ S.mM * α₀)) := by ring
        _ ≤ K * (E * c₁₁) := mul_le_mul_of_nonneg_left this hK
    have h2 : K * (E * c₁₁) < 2 * (K + 1) * E * c₁₁ := by
      have hEc : 0 < E * c₁₁ := by positivity
      have hKE : 0 ≤ K * (E * c₁₁) := mul_nonneg hK hEc.le
      nlinarith only [hKE, hEc]
    linarith only [hBn, h1, h2, hεE]
  -- the form `𝔥` from the clause `move`
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨-, hhl, -, -, -, hnorm, -⟩ := hAll (CubeChart.B Q n hn k q) hBε hBl
  have h1 := landauValueNorm_nonneg (S := cubeT S Q n hn k) (-3)
    (Ds2 (aC (cubeT S Q n hn k)) (supportedConfigValue (cubeT S Q n hn k)
      (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k))
      (D1 (aC (cubeT S Q n hn k)) (supportedConfigValue (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k)) (c.h q)))
  have h2 := landauValueNorm_nonneg (S := cubeT S Q n hn k) (-3)
    (fun i => Lap (aC (cubeT S Q n hn k)) (supportedConfigValue (cubeT S Q n hn k)
      (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k)) (c.h q i))
  have hle : landauFieldNorm (S := cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k)) (fun _ => 1) (c.h q) +
      landauValueNorm (S := cubeT S Q n hn k) (fun _ => 1) (-3)
        (Ds2 (aC (cubeT S Q n hn k)) (supportedConfigValue (cubeT S Q n hn k)
          (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k))
          (D1 (aC (cubeT S Q n hn k)) (supportedConfigValue (cubeT S Q n hn k)
            (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k)) (c.h q))) +
      landauValueNorm (S := cubeT S Q n hn k) (fun _ => 1) (-3)
        (fun i => Lap (aC (cubeT S Q n hn k)) (supportedConfigValue (cubeT S Q n hn k)
          (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k)) (c.h q i)) ≤
      Q.P.Cmm * ‖CubeChart.B Q n hn k q‖ := hnorm
  have hfin : landauFieldNorm (S := cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
      (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k)) (fun _ => 1) (c.h q) ≤
      Q.P.Cmm * ‖CubeChart.B Q n hn k q‖ := by linarith only [h1, h2, hle]
  have hone : supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
      (cubeOne S Q n hn k) = RelativeAverage.oneC := supportedConfigValue_baseOne _ _
  rw [hone] at hfin
  exact ⟨hXl, hXr, hBl, hBr, hBn, hBε, hhl, hfin, hdev1.1, hdev1.2.2.2.1,
    fun b => lt_of_le_of_lt ((cube_base_dev hn h10 k hq hα₀ hsmall₁ hsmall₀ b.2).trans hsmall₀) (by norm_num)⟩

end RetainedSmallField
end CoreLean

end
