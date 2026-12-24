module

public import CoreLean.NearZoneDerived
public import CoreLean.SchwarzCauchy
public import CoreLean.HolomorphicEstimates

@[expose] public section

/-! # `prop:near-pairs`, the data: `‖B(𝐀) − B(0)‖ ⩽ Cα₂`

Proof of `prop:near-pairs`, "The gauge of the cube and the data", the last bound of `eq:near-data`:
"`‖B(𝐀)(c) − B(0)(c)‖ ⩽ Cα₂`, by Lemma `lem:holomorphic-estimates`(iii) for the function `𝐀 ↦ B(𝐀)(c)`, which is
holomorphic and bounded by `1` for `a_n‖𝐀‖_∞` at most a number `r > 0` depending on `L` and `G` only."

We apply Schwarz's lemma (`schwarz_one`) to `t ↦ B(t𝐀)` on the disc `|t| < r/α₂`: there `a_n‖t𝐀‖ ⩽ r`, so that
`B(t𝐀)` is defined and bounded (`nearB_bound`) and holomorphic in `t`: `A(t𝐀) = a₀^{−1}Ψ(a₀t𝐀, a₀𝔥)` is holomorphic
(`analyticOnNhd_psi`), with the bounds of `eq:layer-pair-field` on the layers of `𝖲_j`, so that the data of
`e^{ia₀A(t𝐀)}` (`supported_data_analyticAt`) and their deviation (`deviation_param_analyticAt`) are holomorphic.
* `nearB_param_analyticAt`, `nearB_diff`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  StepCubes Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`t ↦ B(t𝐀)` is holomorphic** at a point `t₀` at which `a_n‖t₀𝐀‖ ⩽ α` on the bonds of `□₀` and the deviation is
defined, for `α`, `β = ‖𝔥‖_{∞,*}` small. -/
theorem nearB_param_analyticAt (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h₀ : ℕ)
    (hh : 1 ≤ h₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), hS S = h₀ → 2 ≤ Q.P.R₂ →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 ≤ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k), j ≤ n →
    ∀ (h A : Form1 N (SequenceAverages.N0 S)) (β α : ℝ) (t₀ : ℂ), 0 ≤ β → 0 < α → 32 * (9 * α + β) ≤ 1 →
      (S.L : ℝ) * (9 * α + β) ≤ c → (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, h μ x ∈ G.lieC) →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ β →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ → sp S.L S.k n * ‖(t₀ • A) μ x‖ ≤ α) →
      SupportDeviationDefined hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
          (nearOne S Q n k j hj)
          (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
            (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h (t₀ • A)))) →
      AnalyticAt ℂ (fun t : ℂ => nearB Q n k j hj h (t • A)) t₀ := by
  classical
  obtain ⟨cA, hcA, hDA⟩ := supported_data_analyticAt G hG hGc h₀ hh
  refine ⟨cA, hcA, ?_⟩
  intro S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h A β α t₀ hβ hα hsmall hLc hAl hhl hland hAb hdef
  have ha := a0_pos S
  obtain ⟨hcol, hRM, hempty⟩ := near_seq_facts S Q hR₂2 hM hϱ hn k hj
  set A₁ : Form1 N (SequenceAverages.N0 S) := t₀ • A with hA₁
  have hA₁l : ∀ μ x, A₁ μ x ∈ G.lieC := fun μ x => (G.lieCSubmodule hG).smul_mem t₀ (hAl μ x)
  have hhb : ∀ i (b : Fin 4 × Site (SequenceAverages.N0 S)),
      b ∈ supportBondSet (nearT S Q n k j hj) ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩
        (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) → sp S.L S.k i * ‖h b.1 b.2‖ ≤ β :=
    near_h_layer S Q hn k hj (by omega) h hland
  have ha0 : a0 S = sp S.L S.k 0 := by
    show eta S.L S.k = (S.L : ℝ) ^ 0 * eta S.L S.k
    rw [pow_zero, one_mul]
  have hα32 : α ≤ 1 / 32 := by linarith only [hsmall, hβ, hα]
  have hβ32 : β ≤ 1 / 32 := by linarith only [hsmall, hβ, hα]
  have hA32 : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ → a0 S * ‖A₁ μ x‖ ≤ 1 / 32 := fun μ x hx => by
    have h1 := hAb μ x hx
    have h2 : a0 S ≤ sp S.L S.k n := ha0 ▸ sp_mono (S := S) (Nat.zero_le n)
    exact ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1).trans hα32
  have hh32 : ∀ b : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k),
      a0 S * ‖h b.val.1 b.val.2‖ ≤ 1 / 32 := fun b => by
    have hb0 : b.val ∈ supportBondSet (nearT S Q n k j hj) ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω 0 ∩
        (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) := by
      refine ⟨⟨?_, b.2.1⟩, ⟨?_, b.2.2⟩⟩ <;> simp [(nearT S Q n k j hj).Ω_zero]
    have h1 := hhb 0 b.val hb0
    rw [← ha0] at h1
    exact h1.trans hβ32
  -- the form `A(t𝐀)` on the bonds of `□₀`
  let A' : ℂ → supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) → Mat :=
    fun t b => nearA h (t • A) b.val.1 b.val.2
  have hA'l : ∀ b, A' t₀ b ∈ G.lieC := fun b =>
    nearA_mem (hG := hG) S h A₁ _ _ (hA₁l _ _) (hhl _ _) (hA32 _ _ b.2) (hh32 b)
  have hlayer : ∀ i (b : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)),
      b.val ∈ supportBondSet (nearT S Q n k j hj) ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩
        (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) →
      sp (nearT S Q n k j hj).L (nearT S Q n k j hj).k i * ‖A' t₀ b‖ ≤ 9 * α + β := by
    intro i b hb
    have hin : i ≤ n := by
      by_contra hlt
      have := hb.1.1
      rw [show (nearT S Q n k j hj).Ω i = ∅ from hempty i (by omega)] at this
      exact this
    have hspi := Lattices.sp_pos (k := S.k) S.Lpos i
    have h1 := norm_nearA_le S h A₁ b.val.1 b.val.2 (hA32 _ _ b.2) (hh32 b)
    have h2 : sp S.L S.k i * ‖A₁ b.val.1 b.val.2‖ ≤ α :=
      (mul_le_mul_of_nonneg_right (sp_mono (S := S) hin) (norm_nonneg _)).trans (hAb _ _ b.2)
    have h3 := hhb i b.val hb
    calc sp S.L S.k i * ‖A' t₀ b‖ ≤ sp S.L S.k i * (9 * ‖A₁ b.val.1 b.val.2‖ + ‖h b.val.1 b.val.2‖) :=
          mul_le_mul_of_nonneg_left h1 hspi.le
      _ = 9 * (sp S.L S.k i * ‖A₁ b.val.1 b.val.2‖) + sp S.L S.k i * ‖h b.val.1 b.val.2‖ := by ring
      _ ≤ 9 * α + β := by linarith only [h2, h3]
  -- the trivial real part
  have hone : supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj) = fun _ _ => 1 := nearOne_value S Q n k j hj
  have hPl : ∀ i μ ν x, μ ≠ ν → PlaqIn ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) μ ν x →
      hs ((plaq (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (nearOne S Q n k j hj)) μ ν x : Mat) - 1) ≤
        0 * (a0 (nearT S Q n k j hj) / sp (nearT S Q n k j hj).L (nearT S Q n k j hj).k i) ^ 2 := by
    intro i μ ν x _ _
    rw [hone, zero_mul]
    exact le_of_eq (by rw [show (fun _ _ => (1 : Matˣ)) = (RelativeAverage.oneC (N := N)) from rfl,
      LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero])
  have hLA : ((nearT S Q n k j hj).L : ℝ) * (9 * α + β) ≤ cA := hLc
  have hD := hDA (nearT S Q n k j hj) hSh hmT _ hcol hRM (nearOne S Q n k j hj)
    (fun b => by rw [show nearOne S Q n k j hj b = 1 from rfl]; exact G.carrier.one_mem)
    (A' t₀) hA'l 0 (9 * α + β) le_rfl (by positivity) (by rw [mul_zero]; exact hcA.le) hLA hPl hlayer
  -- `A(t𝐀) = a₀^{−1}Ψ(a₀t𝐀, a₀𝔥)` is holomorphic in `t`
  have hA'an : AnalyticAt ℂ A' t₀ := by
    rw [analyticAt_pi_iff]
    intro b
    have e : (fun t : ℂ => A' t b) = fun t : ℂ =>
        (aC S)⁻¹ • psi (aC S • (t • A b.val.1 b.val.2)) (aC S • h b.val.1 b.val.2) := by
      funext t
      exact nearA_eq_psi S h (t • A) b.val.1 b.val.2
    rw [e]
    have hn : ∀ X : Mat, ‖aC S • X‖ = a0 S * ‖X‖ := fun X => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have hin : (aC S • (t₀ • A b.val.1 b.val.2), aC S • h b.val.1 b.val.2) ∈
        {w : Mat × Mat | ‖w.1‖ + ‖w.2‖ < Real.log 2} := by
      show ‖aC S • (t₀ • A b.val.1 b.val.2)‖ + ‖aC S • h b.val.1 b.val.2‖ < Real.log 2
      rw [hn, hn]
      have h1 : a0 S * ‖(t₀ • A) b.val.1 b.val.2‖ ≤ 1 / 32 := hA32 _ _ b.2
      have h2 := hh32 b
      have hlog := log_two_gt_eighth
      change a0 S * ‖t₀ • A b.val.1 b.val.2‖ ≤ 1 / 32 at h1
      linarith only [h1, h2, hlog]
    have hpsi : AnalyticAt ℂ (fun w : Mat × Mat => psi w.1 w.2)
        (aC S • (t₀ • A b.val.1 b.val.2), aC S • h b.val.1 b.val.2) := analyticOnNhd_psi _ hin
    have hlin : AnalyticAt ℂ (fun t : ℂ => (aC S • (t • A b.val.1 b.val.2), aC S • h b.val.1 b.val.2)) t₀ :=
      by fun_prop
    have hc : AnalyticAt ℂ (fun t : ℂ => psi (aC S • (t • A b.val.1 b.val.2)) (aC S • h b.val.1 b.val.2)) t₀ :=
      AnalyticAt.comp (g := fun w : Mat × Mat => psi w.1 w.2)
        (f := fun t : ℂ => (aC S • (t • A b.val.1 b.val.2), aC S • h b.val.1 b.val.2)) hpsi hlin
    exact hc.const_smul (c := (aC S)⁻¹)
  -- the deviation
  have hmove : ∀ t : ℂ, restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h (t • A))) = supportMove (nearOne S Q n k j hj) (A' t) :=
    fun t => nearB_move Q n k hj h (t • A)
  have e : (fun t : ℂ => nearB Q n k j hj h (t • A)) = fun t : ℂ =>
      supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
        (nearOne S Q n k j hj) (supportMove (nearOne S Q n k j hj) (A' t)) := by
    funext t
    unfold nearB
    rw [hmove t]
  rw [e]
  rw [hmove t₀] at hdef
  exact deviation_param_analyticAt (nearOne S Q n k j hj) A' t₀ hA'an hdef hD

open Classical in
/-- **`‖B(𝐀) − B(0)‖_∞ ⩽ K'Lα₂`** for `a_n‖𝐀‖_∞ ⩽ α₂` on `□₀` and `‖𝔥‖_{∞,*} ⩽ β`, `Lα₂` and `Lβ` small (see the module
documentation): Schwarz's lemma for `t ↦ B(t𝐀)` on the disc `|t| < 2c/(Lα₂)`, on which `‖B(t𝐀)‖ ⩽ 20Kc`. -/
theorem nearB_diff (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h₀ : ℕ) (hh : 1 ≤ h₀) :
    ∃ c K' : ℝ, 0 < c ∧ 0 ≤ K' ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), hS S = h₀ → 2 ≤ Q.P.R₂ →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 ≤ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k), j ≤ n →
    ∀ (h A : Form1 N (SequenceAverages.N0 S)) (β α₂ : ℝ), 0 ≤ β → 0 < α₂ → (S.L : ℝ) * β ≤ c →
      (S.L : ℝ) * α₂ ≤ c → (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, h μ x ∈ G.lieC) →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ β →
      sp S.L S.k n * sup1On S (cube0 S n k) A ≤ α₂ →
      ‖nearB Q n k j hj h A - nearB Q n k j hj h 0‖ ≤ K' * ((S.L : ℝ) * α₂) := by
  classical
  obtain ⟨c₀, K, hc₀, hK, hBd⟩ := nearB_bound G hG hGc h₀ hh
  obtain ⟨cA, hcA, hAn⟩ := nearB_param_analyticAt G hG hGc h₀ hh
  have hlog := log_two_gt_eighth
  set c : ℝ := min (min (c₀ / 20) (cA / 20)) (min (Real.log 2 / (40 * (K + 1))) (1 / 640)) with hcdef
  have hc : 0 < c := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))
  have k0 : c ≤ c₀ / 20 := (min_le_left _ _).trans (min_le_left _ _)
  have kA : c ≤ cA / 20 := (min_le_left _ _).trans (min_le_right _ _)
  have kl : c ≤ Real.log 2 / (40 * (K + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have k6 : c ≤ 1 / 640 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, 20 * K, hc, by positivity, ?_⟩
  intro S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h A β α₂ hβ hα₂ hLβ hLα hAl hhl hland hAsup
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := by linarith only [hL1]
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  -- the radius `a` of `t𝐀` and the disc `|t| < R`
  set a : ℝ := 2 * c / S.L with hadef
  have ha : 0 < a := by positivity
  have hLa : (S.L : ℝ) * a = 2 * c := by rw [hadef]; field_simp
  have hβc : β ≤ c := le_trans (le_mul_of_one_le_left hβ hL1) hLβ
  have h9 : (S.L : ℝ) * (9 * a + β) ≤ 20 * c := by
    have : (S.L : ℝ) * (9 * a + β) = 9 * ((S.L : ℝ) * a) + (S.L : ℝ) * β := by ring
    rw [this, hLa]; linarith only [hLβ, hc]
  have h32 : 32 * (9 * a + β) ≤ 1 := by
    have ha' : a ≤ 2 * c := by
      rw [hadef, div_le_iff₀ hL0]; nlinarith only [hc, hL1]
    linarith only [ha', hβc, k6]
  have hlogK : K * ((S.L : ℝ) * (9 * a + β)) < Real.log 2 := by
    have h1 : K * ((S.L : ℝ) * (9 * a + β)) ≤ (K + 1) * (20 * c) :=
      (mul_le_mul_of_nonneg_left h9 hK).trans (mul_le_mul_of_nonneg_right (by linarith only) (by positivity))
    have h2 := mul_le_mul_of_nonneg_left kl (by positivity : (0 : ℝ) ≤ 20 * (K + 1))
    rw [show 20 * (K + 1) * (Real.log 2 / (40 * (K + 1))) = Real.log 2 / 2 by field_simp; ring] at h2
    have h3 : (K + 1) * (20 * c) = 20 * (K + 1) * c := by ring
    linarith only [h1, h2, h3, hlog]
  have hAb : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ → sp S.L S.k n * ‖A μ x‖ ≤ α₂ := fun μ x hx => by
    have h1 : ‖A μ x‖ ≤ sup1On S (cube0 S n k) A :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube0 S n k)) q.1)
        (f := fun q => ‖A q.1 q.2‖) (a := (μ, x)) hx
    exact (mul_le_mul_of_nonneg_left h1 hspn.le).trans hAsup
  set R : ℝ := a / α₂ with hRdef
  have hR1 : 2 ≤ R := by
    rw [hRdef, le_div_iff₀ hα₂, hadef, le_div_iff₀ hL0]
    linarith only [hLα]
  have hdisc : ∀ t : ℂ, t ∈ ball (0 : ℂ) R → ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
      sp S.L S.k n * ‖(t • A) μ x‖ ≤ a := fun t ht μ x hx => by
    rw [mem_ball_zero_iff] at ht
    have e : ‖(t • A) μ x‖ = ‖t‖ * ‖A μ x‖ := norm_smul t (A μ x)
    rw [e]
    calc sp S.L S.k n * (‖t‖ * ‖A μ x‖) = ‖t‖ * (sp S.L S.k n * ‖A μ x‖) := by ring
      _ ≤ R * α₂ := mul_le_mul ht.le (hAb μ x hx) (by positivity) (by linarith only [hR1])
      _ = a := by rw [hRdef]; field_simp
  have hsup : ∀ t : ℂ, t ∈ ball (0 : ℂ) R → sp S.L S.k n * sup1On S (cube0 S n k) (t • A) ≤ a := fun t ht => by
    have h1 : sup1On S (cube0 S n k) (t • A) ≤ a / sp S.L S.k n :=
      (supOn_le_iff (div_nonneg ha.le hspn.le)).2 fun q hq => by
        rw [le_div_iff₀ hspn, mul_comm]; exact hdisc t ht q.1 q.2 hq
    calc sp S.L S.k n * sup1On S (cube0 S n k) (t • A) ≤ sp S.L S.k n * (a / sp S.L S.k n) :=
          mul_le_mul_of_nonneg_left h1 hspn.le
      _ = a := by field_simp
  have htl : ∀ t : ℂ, ∀ μ x, (t • A) μ x ∈ G.lieC := fun t μ x => (G.lieCSubmodule hG).smul_mem t (hAl μ x)
  have hpt : ∀ t : ℂ, t ∈ ball (0 : ℂ) R →
      SupportDeviationDefined hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
          (nearOne S Q n k j hj)
          (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
            (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h (t • A)))) ∧
        ‖nearB Q n k j hj h (t • A)‖ ≤ K * ((S.L : ℝ) * (9 * a + β)) := fun t ht => by
    obtain ⟨hdef, hn', -⟩ := hBd S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h (t • A) β a hβ ha h32
      (h9.trans (by linarith only [k0])) hlogK (htl t) hhl hland (hsup t ht)
    exact ⟨hdef, hn'⟩
  -- Schwarz's lemma
  have hdiff : DifferentiableOn ℂ (fun t : ℂ => nearB Q n k j hj h (t • A)) (ball 0 R) := fun t ht =>
    (hAn S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h A β a t hβ ha h32 (h9.trans (by linarith only [kA])) hAl hhl
      hland (hdisc t ht) (hpt t ht).1).differentiableAt.differentiableWithinAt
  have hKb : ∀ y ∈ ball (0 : ℂ) R, ‖nearB Q n k j hj h (y • A) - nearB Q n k j hj h ((0 : ℂ) • A)‖ ≤ 40 * K * c :=
    fun y hy => by
      have h1 := (hpt y hy).2
      have h2 := (hpt 0 (mem_ball_self (by linarith only [hR1]))).2
      have h3 : K * ((S.L : ℝ) * (9 * a + β)) ≤ K * (20 * c) := mul_le_mul_of_nonneg_left h9 hK
      calc ‖nearB Q n k j hj h (y • A) - nearB Q n k j hj h ((0 : ℂ) • A)‖
          ≤ ‖nearB Q n k j hj h (y • A)‖ + ‖nearB Q n k j hj h ((0 : ℂ) • A)‖ := norm_sub_le _ _
        _ ≤ K * (20 * c) + K * (20 * c) := add_le_add (h1.trans h3) (h2.trans h3)
        _ = 40 * K * c := by ring
  have h1R : (1 : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_one]; linarith only [hR1]
  have hS := SchwarzCauchy.schwarz_one hdiff hKb h1R
  rw [one_smul, zero_smul, sub_zero, norm_one, mul_one] at hS
  refine hS.trans (le_of_eq ?_)
  rw [hRdef, hadef]
  field_simp
  ring

end RetainedSmallField
end CoreLean

end
