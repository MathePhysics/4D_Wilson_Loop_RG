module

public import CoreLean.WilsonLoop.Core.CreatedSettingOf
public import CoreLean.WilsonLoop.Core.StepRadiiBounds
public import CoreLean.WilsonLoop.Core.TailData
public import CoreLean.LAStepSizes
public import CoreLean.LABgDefs
public import CoreLean.SA2l

@[expose] public section

/-!
# The source of a step at the representatives of the pairs

The function `𝔟(q; A)` of `prop:localised-action` and the domains of its walks, at the quadruples of the representatives of the space of the new terms
(Core, `lem:space-admissible`, `lem:step-field`, and the proof of `prop:step-r-family`). These are the conditions of the input of the new terms which do
not mention the terms of the operation.

* `FluctStep.adm_objs`: the quadruples of the representatives lie in the domains of the walks of the objects of the step.
* `FluctStep.StepSource`: bound, holomorphy, and covariance of the source.
* `FluctStep.exists_stepSource`: they hold for small fields.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid RetainedVariational LatticePaths RelativeAverage

variable {N : ℕ} [NeZero N]

namespace FluctStep

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
  {F : WalkNums} {Q : PairSetting hG 𝒢.S} {U₀ : Config N (SequenceAverages.N0 𝒢.S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  (O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD Q U₀ γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)

/-- **The quadruples of the representatives lie in the domains of the walks of the objects of the step** (`lem:space-admissible`), if the numbers of these
domains are at least those of the walks of the activities. -/
theorem adm_objs (hRW : F.RW ≤ 𝔫.F.RW) (hcc : F.ccube ≤ 1 / 48) (hγ0 : 0 < γ) (hβ : F.β ≤ 𝒢.Q.βd) (hc : 𝔫.F.cGam' ≤ F.cE) (hγ : 𝔫.γ ≤ γ)
    {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hZ : Z ⊆ X.ΛF) {Br : ℝ} {hBr : 1 ≤ Br} {a₀ a₁ : ℝ} (hr : X.Radii Br a₀ a₁)
    {q : PairOn (N := N) 𝒢.S (X.gs Z)} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
    {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)} {ψ : Form0 N (SequenceAverages.N0 𝒢.S)}
    {p : Form1 N (SequenceAverages.N0 𝒢.S)} (h : 𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ q U A' K ψ p) {Y : Finset (scaleGrid 𝒢.S n).Idx}
    (hY : coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z) :
    Admissible O.hD F.RW (QGamXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX F.cE F.RW n F.cE γ F.β)
      ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).ef ⁻¹' gset 𝒢.S n Y) (X.repQ q U K ψ p) := by
  obtain ⟨-, -, -, -, -, -, -, -, d9⟩ := X.dom
  have hβd : 𝒢.Q.βd < 1 := by rw [𝒢.numbers.βd_eq]; exact d9
  have h0 := (gamF_room X.one_le_M X.CA_nonneg hBr hr.pos₀ hr.pos₁ hr.sum le_rfl (mul_nonneg X.CA_nonneg (by positivity))).1
  rw [add_zero, mul_one, mul_one] at h0
  have hL0 : (0 : ℝ) < 𝒢.S.L := by exact_mod_cast 𝒢.S.Lpos
  have hsz : (20 + 2 * F.RW) * 𝒢.S.L * 𝒢.S.L ^ 𝔫.mw ≤ 𝒢.S.L ^ 𝒢.S.mM :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) X.A.size
  obtain ⟨H1, -, -⟩ := space_admissible_T G hG 𝒢.S n X.A.h28 𝒢.step.lt_k (𝒢.step.empty (n + 2) (by omega)) 𝔫.mw F.RW
    X.hmw hsz X.hC O.hM O.hR O.hD F.ccube F.cE F.cE F.cE γ F.β 𝒢.Q.βd F.RX F.cE_pos le_rfl le_rfl F.cE_le hcc hγ0 F.β_pos hβ hβd
    (X.gs Z) (X.sub_omega hZ) (isCubeUnion_gset 𝒢.step.lt_k Z) a₀ a₁ a₀ Br hr.pos₀ hr.pos₁
    hr.pos₀ hBr (h0.1.trans_le (mul_le_mul_of_nonneg_left hc hL0.le)) (h0.2.trans_le hγ) q U A' (restrK 𝒢.S (X.gs Z) K) (restrψ 𝒢.S (X.gs Z) ψ) p
    h.rep.rep h.rep.real_mem h.boxes
    h.rep.form_mem h.rep.form_sup h.rep.form_grad (h.div.congr_forms X.two_lt (restrK_agree K) (restrψ_agree ψ))
    (restrK_skew h.skew)
  exact H1.mono fun x hx => X.A.cubeSet_subset_Zm hY ((WilsonLoop.ef_mem_gset_iff 𝒢.step.lt_k.le).1 hx)

/-- **The source of the step at the representatives**: the fields of `CreatedInput` and `CreatedInput.IsReady` which do not mention the old terms. -/
structure StepSource (t Bb cΓ : ℝ) : Prop where
  cΓ_le : cΓ ≤ F.cE
  nums : ∀ (U₁ : Config N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)))
    (v : Form1 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)) × Form2 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)) ×
      Form0 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)) × Form1 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)))
    (A : Fd N 𝒢.S n), (∀ μ y, ‖A μ y‖ < 5 / 3 * t) → WilsonLoop.FieldNums O (Quad.move U₁ v) 𝒞.g A Bb
  adm : ∀ {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx}, Z ⊆ X.ΛF → ∀ {Br : ℝ} {hBr : 1 ≤ Br} {a₀ a₁ : ℝ}, X.Radii Br a₀ a₁ →
    ∀ {q : PairOn (N := N) 𝒢.S (X.gs Z)} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
      {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)} {ψ : Form0 N (SequenceAverages.N0 𝒢.S)}
      {p : Form1 N (SequenceAverages.N0 𝒢.S)}, 𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ q U A' K ψ p →
      ∀ Y : Finset (scaleGrid 𝒢.S n).Idx, coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z →
        Admissible O.hD F.RW (QGamXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW n cΓ γ F.β)
          ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).ef ⁻¹' gset 𝒢.S n Y) (X.repQ q U K ψ p)
  rows : ∀ {U₁ U' : Config N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC))}
    {v₁ v' : Form1 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)) × Form2 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)) ×
      Form0 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)) × Form1 N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC))}
    {A : Fd N 𝒢.S n} {X₁ Z₁ : Finset (scaleGrid 𝒢.S n).Idx} {u : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}, (∀ x, u x ∈ G.carrier) →
      WilsonLoop.FieldData O U₁ v₁ 𝒞.g A X₁ Z₁ → (∀ μ y, A μ y ∈ G.lie) → (∀ μ y, ‖A μ y‖ < 5 / 3 * t) →
      (Quad.move U' v').EqOn ((Quad.move U₁ v₁).gauge u) ((walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC).ef ⁻¹' gset 𝒢.S n (X₁ ∪ Z₁)) →
      ∀ b : retainedTripleSetRows (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)
        (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n 𝔫.mw X.hmw X.hC (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC X₁)) (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC Z₁)),
        rowsQ 𝒢.S n 𝔫.mw X.hmw X.hC hG O.σ.cset O.σ.bset 𝔫.rM 𝒞.g (Quad.move U' v') (AdF (u ∘ SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) A) b.val =
          Ad (u (BlockFormDirichlet.LayerBump.initialFine (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) b.val))
            (rowsQ 𝒢.S n 𝔫.mw X.hmw X.hC hG O.σ.cset O.σ.bset 𝔫.rM 𝒞.g (Quad.move U₁ v₁) A b.val)
  rows_holo : ∀ (U₁ : Config N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC))) {w₀ : QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)}
    {A₀ : Fd N 𝒢.S n} {X₁ Z₁ : Finset (scaleGrid 𝒢.S n).Idx}, WilsonLoop.FieldData O U₁ (liftQ hG w₀) 𝒞.g A₀ X₁ Z₁ → (∀ μ y, ‖A₀ μ y‖ < 5 / 3 * t) →
      AnalyticAt ℂ (fun p : QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) × Fd N 𝒢.S n =>
        rowsOf (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n 𝔫.mw X.hmw X.hC (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC X₁)) (WilsonLoop.wcells 𝒢.S n 𝔫.mw X.hmw X.hC Z₁))
          (rowsQ 𝒢.S n 𝔫.mw X.hmw X.hC hG O.σ.cset O.σ.bset 𝔫.rM 𝒞.g (Quad.move U₁ (liftQ hG p.1)) p.2)) (w₀, A₀)

/-- **The source has these properties for small fields**, with `B_𝔟 = C_𝔟 · (5/3)t|g|`. -/
theorem exists_stepSource (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb rs : ℝ, 0 < c ∧ 0 < Cb ∧ 0 < rs ∧ ∀ {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
      (X : FluctStep 𝔫 𝒢 𝒞) {F : WalkNums} {Q : PairSetting hG 𝒢.S} {U₀ : Config N (SequenceAverages.N0 𝒢.S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
      (O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD Q U₀ γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) {m₁ R₁ : ℕ} {CS δ₀ : ℝ}, 𝔫.rM = rM →
      StepSizes 𝒢.S n 𝔫.mw X.hmw X.hC (F.δ / 4) m₁ R₁ CS δ₀ → 27 ≤ 𝒢.S.R → 0 ≤ C₁₉ → F.ccube ≤ c → F.ccube ≤ 1 / 48 → F.RW ≤ 𝔫.F.RW →
      0 < γ → F.β ≤ 𝒢.Q.βd → 𝔫.F.cGam' ≤ F.cE → 𝔫.γ ≤ γ → ∀ {t : ℝ}, 0 < t → 5 / 3 * t * |𝒞.g| ≤ rs →
      X.StepSource O t (Cb * (5 / 3 * t * |𝒞.g|)) F.cE := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hh : 28 ≤ 2 * hS R₀ + 1 := by have := SequenceAverages.L_eq R₀; omega
  obtain ⟨c₁, C₁, r₁, hc₁, hC₁, hr₁, H₁⟩ := WilsonLoop.exists_fieldNums G hG hGc hN (hS R₀) hh rM hrM
  obtain ⟨c₂, C₂, hc₂, hC₂, H₂⟩ := WilsonLoop.exists_rows_transform G hGc hN (hS R₀) hh rM hrM
  obtain ⟨c₃, C₃, hc₃, hC₃, H₃⟩ := WilsonLoop.exists_analyticAt_rowsOf G hGc hN (hS R₀) hh rM hrM
  have ha7 : 0 < a7 (hS R₀) rM := a7_pos hrM
  have hL0 : 0 ≤ Lr (hS R₀) := (Lr_pos _).le
  have hCul : 0 ≤ Cul (hS R₀) rM := by unfold Cul; positivity
  obtain ⟨K₂, hK₂⟩ : ∃ K, K = 1 + 2 * Lr (hS R₀) ^ 3 * C₂ := ⟨_, rfl⟩
  obtain ⟨K₃, hK₃⟩ : ∃ K, K = 1 + 2 * Lr (hS R₀) ^ 3 * C₃ := ⟨_, rfl⟩
  have h2 : 0 < K₂ := by rw [hK₂]; positivity
  have h3 : 0 < K₃ := by rw [hK₃]; positivity
  obtain ⟨d, hd⟩ : ∃ d, d = min (a7 (hS R₀) rM / 2) (min 1 (a7 (hS R₀) rM / (Cul (hS R₀) rM + 1))) := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; exact lt_min (half_pos ha7) (lt_min one_pos (div_pos ha7 (by linarith only [hCul])))
  have hd1 : d < a7 (hS R₀) rM := (hd ▸ min_le_left _ _ : d ≤ _).trans_lt (half_lt_self ha7)
  have hd2 : d ≤ 1 := hd ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hd3 : Cul (hS R₀) rM * d ≤ a7 (hS R₀) rM := by
    have h4 : d ≤ a7 (hS R₀) rM / (Cul (hS R₀) rM + 1) := hd ▸ (min_le_right _ _).trans (min_le_right _ _)
    have h5 := (le_div_iff₀ (by linarith only [hCul])).1 h4
    linarith only [h5, hd0]
  refine ⟨min c₁ (min c₂ c₃), C₁, min r₁ (min (d / K₂) (d / K₃)), lt_min hc₁ (lt_min hc₂ hc₃), hC₁,
    lt_min hr₁ (lt_min (div_pos hd0 h2) (div_pos hd0 h3)), ?_⟩
  intro P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X F Q U₀ γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ O m₁ R₁ CS δ₀ hrr hsz hR27 hC19 hcc h48 hRW hγ0 hβ
    hcG hγ t ht hts
  subst hrr
  have hS0 : hS 𝒢.S = hS R₀ := by unfold hS; rw [𝒢.L_eq]
  have hL28 : 28 ≤ 𝒢.S.L := X.A.h28
  have hA : ∀ A : Fd N 𝒢.S n, (∀ μ y, ‖A μ y‖ < 5 / 3 * t) → ‖(𝒞.g : ℂ) • A‖ ≤ 5 / 3 * t * |𝒞.g| := fun A hA => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun y => (hA μ y).le
  have hs1 := hts.trans (min_le_left _ _)
  have hs2 := (le_div_iff₀ h2).1 (hts.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs3 := (le_div_iff₀ h3).1 (hts.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hq : ∀ {c : ℝ}, F.ccube ≤ c → ∀ q, QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β q 0 ⊆ QSmall G c 9 q := fun hc q =>
    qXT_zero_sub hc q
  have g2 : ∀ x : ℝ, (1 + 2 * Lr (hS 𝒢.S) ^ 3 * C₂) * x = K₂ * x := fun x => by rw [hS0, ← hK₂]
  have g3 : ∀ x : ℝ, (1 + 2 * Lr (hS 𝒢.S) ^ 3 * C₃) * x = K₃ * x := fun x => by rw [hS0, ← hK₃]
  have ga : a7 (hS 𝒢.S) 𝔫.rM = a7 (hS R₀) 𝔫.rM := by rw [hS0]
  have gc : Cul (hS 𝒢.S) 𝔫.rM = Cul (hS R₀) 𝔫.rM := by rw [hS0]
  refine ⟨le_rfl, fun U₁ v A h => ?_, ?_, ?_, ?_⟩
  · have h4 := H₁ O hS0 hsz.lev hsz.RT2 hsz.RTw hsz.L3w hR27 (hq (hcc.trans (min_le_left _ _))) hC19 hsz.R27T F.δ_pos F.β_pos.le hsz.r12 (by omega)
      (by have := hsz.N4; omega) hsz.RM2 hsz.RMT U₁ v 𝒞.g A ((hA A h).trans hs1)
    have h5 : C₁ * ‖(𝒞.g : ℂ) • A‖ ≤ C₁ * (5 / 3 * t * |𝒞.g|) := mul_le_mul_of_nonneg_left (hA A h) hC₁.le
    exact { h4 with Bb_nonneg := h4.Bb_nonneg.trans h5, data := fun X Z h c => (h4.data X Z h c).trans h5 }
  · intro Z hZ Br hBr a₀ a₁ hr q U A' K ψ p h Y hY
    exact X.adm_objs O hRW h48 hγ0 hβ hcG hγ hZ hr h hY
  · intro U₁ U' v₁ v' A X₁ Z₁ u hu hd' hAl hAt he b
    have h4 : K₂ * ‖(𝒞.g : ℂ) • A‖ ≤ d := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right (hA A hAt) h2.le).trans hs2
    have h5 : 0 ≤ K₂ * ‖(𝒞.g : ℂ) • A‖ := mul_nonneg h2.le (norm_nonneg _)
    refine H₂ O hS0 hsz.lev hsz.RT2 hsz.RTw hsz.L3w hsz.threeL (by omega) (hq (hcc.trans ((min_le_right _ _).trans (min_le_left _ _)))) X.lieC hu hd'
      (fun ν z => G.lie_subset_lieC (hAl ν z)) (he.mono Set.inter_subset_left) ((g2 _).trans_le (h4.trans (hd1.le.trans_eq ga.symm))) ?_ b
    have h6 : (K₂ * ‖(𝒞.g : ℂ) • A‖) ^ 2 ≤ d := by
      rw [sq]
      exact (mul_le_mul h4 (h4.trans hd2) h5 hd0.le).trans_eq (mul_one d)
    refine le_of_eq_of_le (congrArg₂ (fun x y : ℝ => x * y ^ 2) gc (g2 _)) ?_
    exact ((mul_le_mul_of_nonneg_left h6 hCul).trans hd3).trans_eq ga.symm
  · intro U₁ w₀ A X₁ Z₁ hd' hAt
    refine H₃ O hS0 hsz.lev hsz.RT2 hsz.RTw hsz.L3w (by omega) (hq (hcc.trans ((min_le_right _ _).trans (min_le_right _ _)))) U₁ hd' ?_
    refine lt_of_eq_of_lt (g3 _) (lt_of_lt_of_eq ?_ ga.symm)
    rw [mul_comm]
    exact ((mul_le_mul_of_nonneg_right (hA A hAt) h3.le).trans hs3).trans_lt hd1

end FluctStep

end WalkFamilies
end CoreLean

end
