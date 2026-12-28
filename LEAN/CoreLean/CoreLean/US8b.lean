module

public import CoreLean.UnitFormBound
public import CoreLean.US8a

@[expose] public section

/-! # `lem:unit-second-entry`, US8b: the bilinear map `C̃^{(2)}(B, B')` is symmetric and bounded

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The term of the current": "the symmetric bilinear map
`C̃^{(2)}(B, B')` of the quadratic map `C̃^{(2)}`, of a norm of at most `2C_um‖B‖_c‖B'‖_c` by `lem:unit-maps`(i) and the
polarisation identity". The formalisation's `C̃^{(2)}(B, B') = ½D²C̃(0)[B, B']` is symmetric where `B ↦ C̃(B)(c)` is
analytic at `0` (the second derivative of a `C^ω` map is symmetric, `isSymmSndFDerivAt_of_omega`), which `lem:unit-maps`(i)
gives; the bound `‖C̃^{(2)}(B)‖ ≤ K‖B‖_c²` of `lem:unit-maps`(i) for small `B` holds for all `B` by homogeneity
(`Ct2_le_all`); then the polarisation and the rescaling `(B, B') ↦ (sB, s^{-1}B')` with `s² = (‖B'‖_c + ε)/(‖B‖_c + ε)`,
`ε → 0`, give `‖C̃^{(2)}(B, B')‖ ≤ 3K‖B‖_c‖B'‖_c` (`Ct2bil_bilin`; the core's `2C_um` with its normalisation of the
polarisation). At `Mⁿ(𝐔)` for `𝐔` small on the box of `c` (`unit_ct2bil_small`, from the proof of `unit_bounds_small`).
* `Ct2bil_comm_of_analytic`, `Ct2_smul`, `Ct2_le_all`, `Ct2bil_bilin`, `unit_ct2bil_small`. -/

open Set
open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RetainedUnit

variable {N : ℕ} {n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`C̃^{(2)}(·, ·)` is symmetric where `B ↦ C̃(B)` is analytic at `0`.** -/
lemma Ct2bil_comm_of_analytic (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ)
    (ha : AnalyticAt ℂ (fun B => Ct V B y μ h) 0) (B B' : Form1 N n) :
    Ct2bil V B B' y μ h = Ct2bil V B' B y μ h := by
  unfold Ct2bil
  congr 1
  exact ha.contDiffAt.isSymmSndFDerivAt_of_omega B B'

lemma Ct2_smul (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) (t : ℂ) (B : Form1 N n) :
    Ct2 V (t • B) y μ h = (t * t) • Ct2 V B y μ h := by
  rw [← Ct2bil_self, Ct2bil_smul_left, Ct2bil_smul_right, Ct2bil_self, smul_smul]

/-- **The quadratic bound of `C̃^{(2)}` for small `B` holds for all `B`** (homogeneity of degree `2`). -/
lemma Ct2_le_all {V : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ} {K r : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hb : ∀ B, normC y h μ B < r → ‖Ct2 V B y μ h‖ ≤ K * normC y h μ B ^ 2) (B : Form1 N n) :
    ‖Ct2 V B y μ h‖ ≤ K * normC y h μ B ^ 2 := by
  by_cases h0 : normC y h μ B < r
  · exact hb B h0
  push_neg at h0
  set a := normC y h μ B with hadef
  have ha : 0 < a := hr.trans_le h0
  set t : ℝ := r / (2 * a) with htdef
  have ht : 0 < t := by positivity
  have hn : normC y h μ ((t : ℂ) • B) = t * a := by
    rw [normC_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hta : t * a = r / 2 := by rw [htdef]; field_simp
  have hlt : normC y h μ ((t : ℂ) • B) < r := by rw [hn, hta]; linarith
  have h1 := hb _ hlt
  rw [Ct2_smul, norm_smul, hn] at h1
  have e : ‖((t : ℂ) * (t : ℂ))‖ = t ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]; ring
  rw [e] at h1
  have h2 : t ^ 2 * ‖Ct2 V B y μ h‖ ≤ t ^ 2 * (K * a ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- **The bilinear bound** `‖C̃^{(2)}(B, B')‖ ≤ 3K‖B‖_c‖B'‖_c` from the symmetry and the quadratic bound. -/
lemma Ct2bil_bilin {V : Config N n} {y : Site n} {μ : Fin 4} {h : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hsym : ∀ B B' : Form1 N n, Ct2bil V B B' y μ h = Ct2bil V B' B y μ h)
    (hq : ∀ B, ‖Ct2 V B y μ h‖ ≤ K * normC y h μ B ^ 2) (B B' : Form1 N n) :
    ‖Ct2bil V B B' y μ h‖ ≤ 3 * K * normC y h μ B * normC y h μ B' := by
  set a := normC y h μ B with hadef
  set b := normC y h μ B' with hbdef
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  -- the bound after the rescaling by `s`
  have key : ∀ s : ℝ, 0 < s → ‖Ct2bil V B B' y μ h‖ ≤ 3 / 2 * K * ((s * a) ^ 2 + (b / s) ^ 2) := by
    intro s hs
    have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    set X := (s : ℂ) • B
    set Y := (s : ℂ)⁻¹ • B'
    have e1 : Ct2bil V B B' y μ h = Ct2bil V X Y y μ h := by
      simp only [X, Y, Ct2bil_smul_left, Ct2bil_smul_right, smul_smul, inv_mul_cancel₀ hs', one_smul]
    have hX : normC y h μ X = s * a := by
      simp only [X]; rw [normC_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    have hY : normC y h μ Y = b / s := by
      simp only [Y]; rw [normC_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]; ring
    have hXY : normC y h μ (X + Y) ≤ s * a + b / s := by
      rw [normC, restrictC_add]
      exact (norm_add_le _ _).trans (by rw [← hX, ← hY]; rfl)
    have hpol := Ct2bil_symm_eq V X Y y μ h
    rw [hsym Y X] at hpol
    have h2 : 2 * ‖Ct2bil V X Y y μ h‖ ≤ K * ((s * a + b / s) ^ 2 + (s * a) ^ 2 + (b / s) ^ 2) := by
      have e2 : 2 * ‖Ct2bil V X Y y μ h‖ = ‖Ct2bil V X Y y μ h + Ct2bil V X Y y μ h‖ := by
        rw [← two_smul ℂ, norm_smul]; norm_num
      rw [e2, hpol]
      have q1 := hq (X + Y)
      have q2 := hq X
      have q3 := hq Y
      rw [hX] at q2
      rw [hY] at q3
      have hXY0 : 0 ≤ normC y h μ (X + Y) := norm_nonneg _
      have q1' : ‖Ct2 V (X + Y) y μ h‖ ≤ K * (s * a + b / s) ^ 2 :=
        q1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hXY0 hXY 2) hK)
      calc ‖Ct2 V (X + Y) y μ h - Ct2 V X y μ h - Ct2 V Y y μ h‖
          ≤ ‖Ct2 V (X + Y) y μ h‖ + ‖Ct2 V X y μ h‖ + ‖Ct2 V Y y μ h‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
        _ ≤ K * (s * a + b / s) ^ 2 + K * (s * a) ^ 2 + K * (b / s) ^ 2 := add_le_add (add_le_add q1' q2) q3
        _ = _ := by ring
    have h3 : (s * a + b / s) ^ 2 ≤ 2 * ((s * a) ^ 2 + (b / s) ^ 2) := by nlinarith [sq_nonneg (s * a - b / s)]
    rw [e1]
    nlinarith [mul_le_mul_of_nonneg_left h3 hK]
  -- the choice `s² = (b + ε)/(a + ε)`
  have heps : ∀ ε : ℝ, 0 < ε → ‖Ct2bil V B B' y μ h‖ ≤ 3 * K * (a + ε) * (b + ε) := by
    intro ε hε
    have hae : 0 < a + ε := by linarith
    have hbe : 0 < b + ε := by linarith
    set t := (b + ε) / (a + ε) with htdef
    have ht : 0 < t := div_pos hbe hae
    set s := Real.sqrt t
    have hs : 0 < s := Real.sqrt_pos.2 ht
    have hss : s ^ 2 = t := Real.sq_sqrt ht.le
    have k := key s hs
    have e1 : (s * a) ^ 2 = t * a ^ 2 := by rw [mul_pow, hss]
    have e2 : (b / s) ^ 2 = b ^ 2 / t := by rw [div_pow, hss]
    rw [e1, e2] at k
    have i1 : t * a ^ 2 ≤ t * (a + ε) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 (by linarith) 2) ht.le
    have i2 : b ^ 2 / t ≤ (b + ε) ^ 2 / t :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hb0 (by linarith) 2) ht.le
    have f1 : t * (a + ε) ^ 2 = (a + ε) * (b + ε) := by rw [htdef]; field_simp
    have f2 : (b + ε) ^ 2 / t = (a + ε) * (b + ε) := by rw [htdef]; field_simp
    have := mul_le_mul_of_nonneg_left (add_le_add i1 i2) (by positivity : (0 : ℝ) ≤ 3 / 2 * K)
    rw [f1, f2] at this
    nlinarith
  have hc : Continuous (fun ε : ℝ => 3 * K * (a + ε) * (b + ε)) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ => 3 * K * (a + ε) * (b + ε)) (𝓝[>] 0) (𝓝 (3 * K * a * b)) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => heps ε hε)

end RetainedUnit

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages Blocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open scoped Classical in
/-- **`‖C̃^{(2)}(B, B')(c)‖ ≤ 3C_b‖B‖_c‖B'‖_c` at `Mⁿ(𝐔)`** for `𝐔` small on the box of `c` (the proof of
`unit_bounds_small` up to the moved configuration `e^{iX₀}W` on the box, then `Ct2bil_congr`, `lem:unit-maps`(i) and
`Ct2bil_bilin`). -/
theorem unit_ct2bil_small [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h)
    (h28 : 28 ≤ 2 * h + 1) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {n : ℕ}, n < S.k → ∀ {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
        {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      SmallWith G S n Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      ∀ (y : Site (nn (hS S) S.mT S.k n)) (μ : Fin 4), (⋃ z ∈ DeltaP y (hS S), blockN S n z) ⊆ Q →
        ∀ B B' : Form1 N (nn (hS S) S.mT S.k n),
          ‖Ct2bil (RetainedUnit.Vq (hS S) S.mT S.k U n) B B' y μ (hS S)‖ ≤
            3 * Cb * normC y (hS S) μ B * normC y (hS S) μ B' := by
  obtain ⟨c₁, C, hc₁, hC, hDec⟩ := ulf_decomp G hGc hN h hh
  obtain ⟨cp, hcp, hPl⟩ := ulf_plaq G hGc hN h hh
  obtain ⟨cl, hcl, hLie⟩ := ulf_lieC G hGc hN h hh
  obtain ⟨cum, Cum, hcum, hCum, hUM⟩ := unitMaps G hGc h 1 h28 one_pos
  set K : ℝ := ((2 * h + 1 : ℕ) : ℝ) ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set m : ℝ := min c₁ (min cp (min cl (cum / (20 + C)))) with hm
  have hm0 : 0 < m := lt_min hc₁ (lt_min hcp (lt_min hcl (by positivity)))
  refine ⟨min (1 / 512) (m / K), Cum, lt_min (by norm_num) (by positivity), hCum, ?_⟩
  intro S hSh hlev n hn Q U0 B α α₁ hα hα₁ hsm hSW U hU y μ hbox
  subst hSh
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  have hLK : (S.L : ℝ) ^ 2 = K := by rw [hK, L_eq S]
  have h512 : α ≤ 1 / 512 := by
    have := hsm.le.trans (min_le_left _ _); linarith
  have hKs : K * (α + α₁) < m := by
    have := hsm.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ hK0] at this; linarith
  set α' : ℝ := (S.L : ℝ) ^ 2 * α with hα'd
  set α₁' : ℝ := (S.L : ℝ) ^ 2 * α₁ with hα₁'d
  have hs' : α' + α₁' = K * (α + α₁) := by rw [hα'd, hα₁'d, hLK]; ring
  have hα' : 0 ≤ α' := by positivity
  have hα₁' : 0 ≤ α₁' := by positivity
  have hsm1 : α' + α₁' < c₁ := by rw [hs']; exact hKs.trans_le (min_le_left _ _)
  have hsm2 : α' + α₁' < cp := by
    rw [hs']; exact hKs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsm3 : α' + α₁' < cl := by
    rw [hs']; exact hKs.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsm4 : α' + α₁' ≤ cum / (20 + C) := by
    rw [hs']; exact hKs.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Ug, hUg, hUgQ⟩ := WalkLocalTransports.smallWith_gField hSW
  have hPW := WalkLocalTransports.plaqWith_of_small G (n := n) (Nat.le_succ n) hSW hα hα₁ h512 hUgQ
  have hPg : ∀ κ x, x ∈ Q → x + unit _ κ ∈ Q → U κ x = AverageHolo.moveC Ug B κ x := fun κ x h1 h2 => by
    rw [hU κ x h1 h2]
    simp only [AverageHolo.moveC, hUgQ κ x h1 h2]
  have hblk : ∀ z ∈ DeltaP y (hS S), blockN S n z ⊆ Q := fun z hz w hw => hbox (Set.mem_biUnion hz hw)
  set W : Config N (nn (hS S) S.mT S.k n) := gExt G (RetainedUnit.Vq (hS S) S.mT S.k Ug n) with hWd
  set X0 : Form1 N (nn (hS S) S.mT S.k n) := ulfX S n Ug B with hX0d
  have hdec : ∀ ν z, blockN S n z ⊆ Q → blockN S n (z + unit _ ν) ⊆ Q →
      RetainedUnit.Vq (hS S) S.mT S.k U n ν z = expU (Complex.I • X0 ν z) * W ν z ∧
      ‖X0 ν z‖ ≤ C * α₁' ∧ X0 ν z ∈ G.lieC ∧ RetainedUnit.Vq (hS S) S.mT S.k Ug n ν z ∈ G.carrier := by
    intro ν z h1 h2
    obtain ⟨e, hb, hV0⟩ := hDec S rfl n hn.le Q Ug hUg B α' α₁' hα' hα₁' hsm1 hPW ν z h1 h2
    have hG : RetainedUnit.Vq (hS S) S.mT S.k Ug n ν z ∈ G.carrier := by
      rw [hV0]; exact SFBounds.VBchain_mem _ _ _ G hGc _ hUg n ν z
    have hloc : RetainedUnit.Vq (hS S) S.mT S.k U n ν z =
        RetainedUnit.Vq (hS S) S.mT S.k (AverageHolo.moveC Ug B) n ν z :=
      Vq_local_blocks S hn.le hlev hPg h1 h2
    refine ⟨?_, hb, hLie S rfl n hn.le Q Ug hUg B α' α₁' hα' hα₁' hsm3 hPW ν z h1 h2, hG⟩
    rw [hloc, e, hWd, gExt_eq hG]
  have hplaq : ∀ μ' ν' z, z ∈ DeltaP y (hS S) → z + unit _ μ' ∈ DeltaP y (hS S) →
      z + unit _ ν' ∈ DeltaP y (hS S) → z + unit _ μ' + unit _ ν' ∈ DeltaP y (hS S) →
      hs (((plaq W μ' ν' z : GLN) : Mat) - 1) ≤ 20 * α' := by
    intro μ' ν' z h0 h1 h2 h3
    have e3 : z + unit _ ν' + unit _ μ' = z + unit _ μ' + unit _ ν' := add_right_comm _ _ _
    have g1 := (hdec μ' z (hblk _ h0) (hblk _ h1)).2.2.2
    have g2 := (hdec ν' (z + unit _ μ') (hblk _ h1) (hblk _ h3)).2.2.2
    have g3 := (hdec μ' (z + unit _ ν') (hblk _ h2) (by rw [e3]; exact hblk _ h3)).2.2.2
    have g4 := (hdec ν' z (hblk _ h0) (hblk _ h2)).2.2.2
    rw [hWd, gExt_plaq_eq _ μ' ν' z g1 g2 g3 g4]
    exact hPl S rfl n hn.le Q Ug hUg B α' α₁' hα' hα₁' hsm2 hPW μ' ν' z (hblk _ h0) (hblk _ h1) (hblk _ h2)
      (hblk _ h3)
  have hX : ∀ ν z, z ∈ DeltaP y (hS S) → z + unit _ ν ∈ DeltaP y (hS S) →
      X0 ν z ∈ G.lieC ∧ ‖X0 ν z‖ ≤ C * α₁' := fun ν z h1 h2 =>
    ⟨(hdec ν z (hblk _ h1) (hblk _ h2)).2.2.1, (hdec ν z (hblk _ h1) (hblk _ h2)).2.1⟩
  have hsum : 20 * α' + C * α₁' ≤ cum := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 20 + C)).1 hsm4
    have e : (α' + α₁') * (20 + C) = 20 * α' + C * α₁' + (20 * α₁' + C * α') := by ring
    nlinarith [mul_nonneg hC hα']
  obtain ⟨-, hQb, -, -, -, -⟩ := hUM (nn (hS S) S.mT S.k n) (eight_h_le_nn hh S.one_le_mT hn) y μ W X0
    (20 * α') (C * α₁') (gExt_isG G _) hplaq hX (by positivity) (by positivity) hsum
  have hagr : ∀ ν z, BondBc y (hS S) μ ν z →
      RetainedUnit.Vq (hS S) S.mT S.k U n ν z = AverageHolo.moveC W X0 ν z := fun ν z hz =>
    (hdec ν z (hblk _ (inBc_deltaP hz.1)) (hblk _ (inBc_deltaP hz.2))).1
  intro B B'
  have hroom' : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := hroom
  rw [Ct2bil_congr hroom' hagr]
  have hc0 : normC y (hS S) μ (0 : Form1 N (nn (hS S) S.mT S.k n)) < cum := by
    rw [normC_zero]; exact hcum
  have hpa := (hQb 0 hc0).2.2.2
  have hin : AnalyticAt ℂ (fun B'' : Form1 N (nn (hS S) S.mT S.k n) => (X0, B'')) 0 :=
    analyticAt_const.prod analyticAt_id
  have ha := hpa.comp hin
  have ha' : AnalyticAt ℂ (fun B'' => Ct (AverageHolo.moveC W X0) B'' y μ (hS S)) 0 := ha
  have hsym := RetainedUnit.Ct2bil_comm_of_analytic (AverageHolo.moveC W X0) y μ (hS S) ha'
  have hq : ∀ B'' : Form1 N (nn (hS S) S.mT S.k n),
      ‖Ct2 (AverageHolo.moveC W X0) B'' y μ (hS S)‖ ≤ Cum * normC y (hS S) μ B'' ^ 2 :=
    RetainedUnit.Ct2_le_all (V := AverageHolo.moveC W X0) hcum hCum fun B'' hB'' => (hQb B'' hB'').2.1
  exact RetainedUnit.Ct2bil_bilin (V := AverageHolo.moveC W X0) (y := y) (μ := μ) (h := hS S) hCum hsym hq B B'

end WalkFamilies
end CoreLean

end
