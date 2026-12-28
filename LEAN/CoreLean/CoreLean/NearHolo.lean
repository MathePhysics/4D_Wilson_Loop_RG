module

public import CoreLean.NearSum
public import CoreLean.WilsonLoop.Lattice.ConfigHol
public import CoreLean.NearSecondEntry
public import CoreLean.SS6c

@[expose] public section

/-! # `prop:near-pairs`, "Holomorphy"

"`B''` is holomorphic in `(A', 𝐀, B')`, through `𝔥` (Proposition `prop:cube-gauge`) and the averages, and so are
`𝓗(B'')`, `w_{B''}`, and `W`; the pair is holomorphic in them."
* `nearB_pair_analyticAt`: `(𝔥, 𝐀) ↦ B(𝐀)` is holomorphic (as `nearB_param_analyticAt`).
* `near_holo`: the configuration `e^{ia₀𝓗(B'')}` and its current at each bond are holomorphic in `(A', 𝐀, B')`, for
  `𝔥 = 𝔥(A')` holomorphic in `A'` (`cube_point_analytic`). -/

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

open Classical in
/-- **`(𝔥, 𝐀) ↦ B(𝐀)` is holomorphic** (the data `B(𝐀)` of `def:near-data` as a function of `𝔥` and `𝐀` jointly) at a
point at which `a_n‖𝐀‖ ⩽ α` on the bonds of `□₀`, `‖𝔥‖_{∞,*} ⩽ β`, and the deviation is defined (as
`nearB_param_analyticAt`). -/
theorem nearB_pair_analyticAt (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h₀ : ℕ)
    (hh : 1 ≤ h₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), hS S = h₀ → 2 ≤ Q.P.R₂ →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 ≤ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k), j ≤ n →
    ∀ (h A : Form1 N (SequenceAverages.N0 S)) (β α : ℝ), 0 ≤ β → 0 < α → 32 * (9 * α + β) ≤ 1 →
      (S.L : ℝ) * (9 * α + β) ≤ c → (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, h μ x ∈ G.lieC) →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ β →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ → sp S.L S.k n * ‖A μ x‖ ≤ α) →
      SupportDeviationDefined hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
          (nearOne S Q n k j hj)
          (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
            (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A))) →
      AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        nearB Q n k j hj p.1 p.2) (h, A) := by
  classical
  obtain ⟨cA, hcA, hDA⟩ := supported_data_analyticAt G hG hGc h₀ hh
  refine ⟨cA, hcA, ?_⟩
  intro S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h A β α hβ hα hsmall hLc hAl hhl hland hAb hdef
  have ha := a0_pos S
  obtain ⟨hcol, hRM, hempty⟩ := near_seq_facts S Q hR₂2 hM hϱ hn k hj
  set A₁ : Form1 N (SequenceAverages.N0 S) := A with hA₁
  have hA₁l : ∀ μ x, A₁ μ x ∈ G.lieC := hAl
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
  let A' : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) →
      supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) → Mat :=
    fun p b => nearA p.1 p.2 b.val.1 b.val.2
  have hA'l : ∀ b, A' (h, A) b ∈ G.lieC := fun b =>
    nearA_mem (hG := hG) S h A₁ _ _ (hA₁l _ _) (hhl _ _) (hA32 _ _ b.2) (hh32 b)
  have hlayer : ∀ i (b : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)),
      b.val ∈ supportBondSet (nearT S Q n k j hj) ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩
        (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) →
      sp (nearT S Q n k j hj).L (nearT S Q n k j hj).k i * ‖A' (h, A) b‖ ≤ 9 * α + β := by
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
    calc sp S.L S.k i * ‖A' (h, A) b‖ ≤ sp S.L S.k i * (9 * ‖A₁ b.val.1 b.val.2‖ + ‖h b.val.1 b.val.2‖) :=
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
    (A' (h, A)) hA'l 0 (9 * α + β) le_rfl (by positivity) (by rw [mul_zero]; exact hcA.le) hLA hPl hlayer
  -- `A(𝐀) = a₀^{−1}Ψ(a₀𝐀, a₀𝔥)` is holomorphic in `(𝔥, 𝐀)`
  have hA'an : AnalyticAt ℂ A' (h, A) := by
    rw [analyticAt_pi_iff]
    intro b
    have e : (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) => A' p b) =
        fun p => (aC S)⁻¹ • psi (aC S • p.2 b.val.1 b.val.2) (aC S • p.1 b.val.1 b.val.2) := by
      funext p
      exact nearA_eq_psi S p.1 p.2 b.val.1 b.val.2
    rw [e]
    have hn : ∀ X : Mat, ‖aC S • X‖ = a0 S * ‖X‖ := fun X => by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have hin : (aC S • A b.val.1 b.val.2, aC S • h b.val.1 b.val.2) ∈
        {w : Mat × Mat | ‖w.1‖ + ‖w.2‖ < Real.log 2} := by
      show ‖aC S • A b.val.1 b.val.2‖ + ‖aC S • h b.val.1 b.val.2‖ < Real.log 2
      rw [hn, hn]
      have h1 : a0 S * ‖A b.val.1 b.val.2‖ ≤ 1 / 32 := hA32 _ _ b.2
      have h2 := hh32 b
      have hlog := log_two_gt_eighth
      linarith only [h1, h2, hlog]
    have hpsi : AnalyticAt ℂ (fun w : Mat × Mat => psi w.1 w.2)
        (aC S • A b.val.1 b.val.2, aC S • h b.val.1 b.val.2) := analyticOnNhd_psi _ hin
    have hlin : AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        (aC S • p.2 b.val.1 b.val.2, aC S • p.1 b.val.1 b.val.2)) (h, A) := by
      have l2 : AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
          p.2 b.val.1 b.val.2) (h, A) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) b.val.2).comp
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat)
            b.val.1).comp (ContinuousLinearMap.snd ℂ (Form1 N (SequenceAverages.N0 S))
              (Form1 N (SequenceAverages.N0 S))))).analyticAt _
      have l1 : AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
          p.1 b.val.1 b.val.2) (h, A) :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) b.val.2).comp
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat)
            b.val.1).comp (ContinuousLinearMap.fst ℂ (Form1 N (SequenceAverages.N0 S))
              (Form1 N (SequenceAverages.N0 S))))).analyticAt _
      exact (l2.const_smul (c := aC S)).prod (l1.const_smul (c := aC S))
    have hc : AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        psi (aC S • p.2 b.val.1 b.val.2) (aC S • p.1 b.val.1 b.val.2)) (h, A) :=
      AnalyticAt.comp (g := fun w : Mat × Mat => psi w.1 w.2)
        (f := fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
          (aC S • p.2 b.val.1 b.val.2, aC S • p.1 b.val.1 b.val.2)) hpsi hlin
    exact hc.const_smul (c := (aC S)⁻¹)
  -- the deviation
  have hmove : ∀ p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S),
      restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA p.1 p.2)) = supportMove (nearOne S Q n k j hj) (A' p) :=
    fun p => nearB_move Q n k hj p.1 p.2
  have e : (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      nearB Q n k j hj p.1 p.2) = fun p =>
      supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
        (nearOne S Q n k j hj) (supportMove (nearOne S Q n k j hj) (A' p)) := by
    funext p
    unfold nearB
    rw [hmove p]
  rw [e]
  rw [hmove (h, A)] at hdef
  exact deviation_param_analyticAt (nearOne S Q n k j hj) A' (h, A) hA'an hdef hD

/-- **Holomorphy of the near pair** (step 10, see the module documentation): for a form `𝔥(A')` holomorphic in `A'` at
the point and `(𝔥, 𝐀) ↦ B(𝐀)` holomorphic at `(𝔥(A'), 𝐀)`, the entries of `e^{ia₀𝓗(B'')}`, `B'' = τB(𝐀) + B'` in the
polydisc of the chart, and its current are holomorphic in `(A', 𝐀, B')` (`current_family_analyticAt`). -/
theorem near_holo {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)}
    {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Hf : E → Form1 N (SequenceAverages.N0 S)) (A' : E) (A : Form1 N (SequenceAverages.N0 S))
    (B' : LBond (nearT S Q n k j hj) → Mat) (τ : ℝ) (hh : AnalyticAt ℂ Hf A')
    (hB : AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      nearB Q n k j hj p.1 p.2) (Hf A', A))
    (hR : ‖(τ : ℂ) • nearB Q n k j hj (Hf A') A + B'‖ < Q.P.C_d * cubeEps S Q)
    (hl : ∀ cb, ((τ : ℂ) • nearB Q n k j hj (Hf A') A + B') cb ∈ G.lieC) :
    ∀ μ x, AnalyticAt ℂ (fun p : E × Form1 N (SequenceAverages.N0 S) × (LBond (nearT S Q n k j hj) → Mat) =>
        ((nearE (S := S) c ((τ : ℂ) • nearB Q n k j hj (Hf p.1) p.2.1 + p.2.2) μ x : Matˣ) : Mat)) (A', A, B') ∧
      AnalyticAt ℂ (fun p : E × Form1 N (SequenceAverages.N0 S) × (LBond (nearT S Q n k j hj) → Mat) =>
        current (aC S) hG (nearE (S := S) c ((τ : ℂ) • nearB Q n k j hj (Hf p.1) p.2.1 + p.2.2)) μ x)
        (A', A, B') := by
  have hF : AnalyticAt ℂ (fun p : E × Form1 N (SequenceAverages.N0 S) × (LBond (nearT S Q n k j hj) → Mat) =>
      Hf p.1) (A', A, B') := hh.comp analyticAt_fst
  have hpair : AnalyticAt ℂ (fun p : E × Form1 N (SequenceAverages.N0 S) × (LBond (nearT S Q n k j hj) → Mat) =>
      (Hf p.1, p.2.1)) (A', A, B') := hF.prod (analyticAt_fst.comp analyticAt_snd)
  have hBp : AnalyticAt ℂ (fun p : E × Form1 N (SequenceAverages.N0 S) × (LBond (nearT S Q n k j hj) → Mat) =>
      nearB Q n k j hj (Hf p.1) p.2.1) (A', A, B') :=
    AnalyticAt.comp (g := fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      nearB Q n k j hj p.1 p.2)
      (f := fun p : E × Form1 N (SequenceAverages.N0 S) × (LBond (nearT S Q n k j hj) → Mat) => (Hf p.1, p.2.1))
      hB hpair
  have hBB : AnalyticAt ℂ (fun p : E × Form1 N (SequenceAverages.N0 S) × (LBond (nearT S Q n k j hj) → Mat) =>
      (τ : ℂ) • nearB Q n k j hj (Hf p.1) p.2.1 + p.2.2) (A', A, B') :=
    (hBp.const_smul (c := (τ : ℂ))).add (analyticAt_snd.comp analyticAt_snd)
  obtain ⟨-, -, hAll⟩ := c.move
  have hH := (hAll _ hR hl).1
  have hHc : AnalyticAt ℂ (fun p : E × Form1 N (SequenceAverages.N0 S) × (LBond (nearT S Q n k j hj) → Mat) =>
      nearH c ((τ : ℂ) • nearB Q n k j hj (Hf p.1) p.2.1 + p.2.2)) (A', A, B') :=
    AnalyticAt.comp (g := nearH c)
      (f := fun p : E × Form1 N (SequenceAverages.N0 S) × (LBond (nearT S Q n k j hj) → Mat) =>
        (τ : ℂ) • nearB Q n k j hj (Hf p.1) p.2.1 + p.2.2) hH hBB
  have hent : ∀ μ x, AnalyticAt ℂ (fun p : E × Form1 N (SequenceAverages.N0 S) × (LBond (nearT S Q n k j hj) → Mat) =>
      ((nearE (S := S) c ((τ : ℂ) • nearB Q n k j hj (Hf p.1) p.2.1 + p.2.2) μ x : Matˣ) : Mat)) (A', A, B') :=
    fun μ x => by
      have e : (fun p : E × Form1 N (SequenceAverages.N0 S) × (LBond (nearT S Q n k j hj) → Mat) =>
          ((nearE (S := S) c ((τ : ℂ) • nearB Q n k j hj (Hf p.1) p.2.1 + p.2.2) μ x : Matˣ) : Mat)) =
          fun p => NormedSpace.exp ((Complex.I * aC S) •
            nearH c ((τ : ℂ) • nearB Q n k j hj (Hf p.1) p.2.1 + p.2.2) μ x) := by
        funext p
        rw [nearE_apply]
        rfl
      rw [e]
      have hc := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hHc μ) x
      exact (NormedSpace.exp_analytic _).comp (hc.fun_const_smul (c := Complex.I * aC S))
  exact fun μ x => ⟨hent μ x, current_family_analyticAt (aC S) hG _ (fun μ' x' => hent μ' x') μ x⟩

end RetainedSmallField
end CoreLean

end
