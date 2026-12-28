module

public import CoreLean.WilsonLoop.Core.StepPotentialBounded
public import CoreLean.WilsonLoop.Core.StepLayerArg

@[expose] public section

/-!
# The outer field of a step as a free argument

Core (`BALABAN_CORE.tex`), the remark after `prop:inner-pairs` and `thm:step-density`(iii): the terms of a step which contain the outer field `A^out` are holomorphic in it, as an arbitrary complex change
of the field, and not only through the rotation and the boundary field. The boundary field `h_{n+1}` of the last scale enters a step through the outer field only, so that this argument can carry the
outer field itself: at the arguments `x` the outer field is here `h_{n+1}` on the outer bonds, with values in `𝔤^c`.

* `RepArgs.freeOuterFd`: this field; `freeArgs`: the arguments at which it is at most `T`, with the bounds of a step for the pair.
* `isFieldArg_freeOuterFd`, `isLayerArg_freeOuterFd`, `rangedArgs_freeOuterFd`: it is a field of the arguments, below the thresholds of the localised action and of the ranged potentials.
* `StepParts.of_freeArgs`: the parts of the potentials of a step at this field.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkBridge WalkLocal MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational RetainedSmallField
  WalkFamilies PairConcrete GridMaps WalkFamilies.ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {j : ℕ} {P : Type*}

section Field

variable {S : SeqDom} {n : ℕ} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {Yt Ys : Set (Tor (ellT S.L S.mT))} {βd t n' γ₀ Tm : ℝ} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {Bw Rc : Set (Bd S n)} {i : Fin j}
  {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) j)} {F : ScaleForms N (SequenceAverages.N0 S)} {x : RepArgs N (SequenceAverages.N0 S) j}
  {Y D An : Finset (Site (SequenceAverages.N0 S))}

variable (hmw hC Bw Rc i) in
/-- **The outer field as an argument**: the form `h_{i+1}` of the arguments on the bonds of `Bw` in `Rc`, and zero on the other bonds. -/
def RepArgs.freeOuterFd (x : RepArgs N (SequenceAverages.N0 S) j) : Fd N S n := fun μ y =>
  if (μ, y) ∈ Rc ∧ (μ, y) ∈ Bw then x.h i (fineRec hmw hC (μ, y)).1 (fineRec hmw hC (μ, y)).2 else 0

variable (hG S hmw hC Yt Ys βd t n' γ₀ Tm Bw i 𝒟) in
/-- **The arguments of `𝒟` with the bounds of a step for the pair and an outer field of a size of at most `T`** at the bonds of `Bw`. -/
def freeArgs : Set (RepArgs N (SequenceAverages.N0 S) j) :=
  {x | x ∈ 𝒟 ∧ IsStepArg hG S Yt Ys βd t n' γ₀ x.U x.A x.K x.ψ x.p ∧ (∀ l μ y, x.h l μ y ∈ G.lieC) ∧
    ∀ b ∈ Bw, ‖x.h i (fineRec hmw hC b).1 (fineRec hmw hC b).2‖ ≤ Tm}

theorem RepArgs.freeOuterFd_eq_zero {μ : Fin 4} {y : Site (nn (hS S) S.mT S.k n)} (h : (μ, y) ∉ Rc) : x.freeOuterFd hmw hC Bw Rc i μ y = 0 := ite_eq_right fun h' => h h'.1

theorem RepArgs.norm_freeOuterFd_le (hT : 0 ≤ Tm) (hx : x ∈ freeArgs hG S hmw hC Yt Ys βd t n' γ₀ Tm Bw i 𝒟) (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)) :
    ‖x.freeOuterFd hmw hC Bw Rc i μ y‖ ≤ Tm := by
  unfold RepArgs.freeOuterFd
  split_ifs with h
  · exact hx.2.2.2 _ h.2
  · rwa [norm_zero]

theorem RepArgs.analyticAt_freeOuterFd {x₀ : RepArgs N (SequenceAverages.N0 S) j} (z₀ : RepCoords hG (SequenceAverages.N0 S) j) :
    AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 S) j => (x₀.ofCoords z).freeOuterFd hmw hC Bw Rc i) z₀ := by
  refine AnalyticAt.pi fun μ => AnalyticAt.pi fun y => ?_
  by_cases h : (μ, y) ∈ Rc ∧ (μ, y) ∈ Bw
  · have h3 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 S) j => z.2.2.2) z₀ := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
    have h4 := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h3 i) (fineRec hmw hC (μ, y)).1) (fineRec hmw hC (μ, y)).2
    exact (((G.lieCSubmodule hG).subtypeL.analyticAt _).comp h4).congr (Filter.Eventually.of_forall fun z => (ite_eq_left h).symm)
  · exact analyticAt_const.congr (Filter.Eventually.of_forall fun z => (ite_eq_right h).symm)

/-- **The outer field as an argument is a field of the arguments.** -/
theorem isFieldArg_freeOuterFd (hY : ∀ b ∈ Rc, b ∈ Bw → (fineRec hmw hC b).2 ∈ Y) (hR : ∀ b ∈ Rc, b ∈ Bw → fineRec hmw hC b ∈ Rb i) :
    IsFieldArg (S := S) hG Y D Rb An F (freeArgs hG S hmw hC Yt Ys βd t n' γ₀ Tm Bw i 𝒟) (fun x => x.freeOuterFd hmw hC Bw Rc i) := by
  refine ⟨fun x hx _ _ μ y => ?_, fun x₀ O _ _ _ z _ => RepArgs.analyticAt_freeOuterFd z, fun x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 => funext fun μ => funext fun y => ?_⟩
  · unfold RepArgs.freeOuterFd
    split_ifs
    · exact hx.2.2.1 _ _ _
    · exact (G.lieCSubmodule hG).zero_mem
  · change _ = Ad _ _
    unfold RepArgs.freeOuterFd
    split_ifs with h
    · exact k10.h i _ _ (hR _ h.1 h.2)
    · exact (map_zero (RelativeAverage.AdL _)).symm

end Field

section Ranged

variable {rM : ℝ} {F₁ : WalkNums} {S : SeqDom} {n : ℕ} {hj : n < S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
  {O : StepObjs hG rM F₁ hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}

/-- **The arguments with a free outer field satisfy the hypotheses of the ranged potentials.** -/
theorem rangedArgs_freeOuterFd {Yt Ys : Set (Tor (ellT S.L S.mT))} {βd t n' γ₀ Tm g t₁ : ℝ} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {i : Fin j}
    {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) j)} {f : ScaleForms N (SequenceAverages.N0 S)} {Bw Rc R : Set (Bd S n)} {Y D An : Finset (Site (SequenceAverages.N0 S))}
    {Y' : Finset (scaleGrid S n).Idx} (hY' : Cubes.IsConn Y') (hg : 0 < g) (hT : 0 ≤ Tm) (ht₁ : 0 < t₁)
    (hY : ∀ b ∈ Rc, b ∈ Bw → (fineRec hmw' hC b).2 ∈ Y) (hRb : ∀ b ∈ Rc, b ∈ Bw → fineRec hmw' hC b ∈ Rb i)
    (hD : ∀ z, S.ef z ∈ gset S n Y' → z ∈ walkZone O.hD F₁.RW → z ∈ D)
    (hadm : ∀ {x : RepArgs N (SequenceAverages.N0 S) j}, x.IsBase G → x.LieForms G → IsStepArg hG S Yt Ys βd t n' γ₀ x.U x.A x.K x.ψ x.p →
      WalkFamilies.Admissible O.hD F₁.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F₁.ccube F₁.cE F₁.RX γ F₁.β) (S.ef ⁻¹' gset S n Y') (RepArgs.quad (T := walkSeq S n mw hmw' hC) x))
    {Cb rs : ℝ} (hCb : 0 ≤ Cb)
    (hnums : ∀ (U₁ : Config N (SequenceAverages.N0 S))
      (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
      (A : Fd N S n), ‖(g : ℂ) • A‖ ≤ rs → FieldNums O (Quad.move U₁ v) g A (Cb * ‖(g : ℂ) • A‖))
    (hrs : g * (t₁ + Tm) ≤ rs) (hrows : 16 * Real.exp (112 * κp) * (Cb * (g * (t₁ + Tm))) ≤ c₁₂) :
    RangedArgs hG O Y D Rb An f (freeArgs hG S hmw' hC Yt Ys βd t n' γ₀ Tm Bw i 𝒟) (fun x => x.freeOuterFd hmw' hC Bw Rc i) R t₁ (t₁ + Tm) g (Cb * (g * (t₁ + Tm))) Yt Ys βd t n' γ₀ Y' := by
  have h0 : 0 < t₁ + Tm := by linarith only [hT, ht₁]
  have hlt : ∀ x ∈ freeArgs hG S hmw' hC Yt Ys βd t n' γ₀ Tm Bw i 𝒟, ∀ A ∈ SmallFd G R t₁, ∀ μ y, ‖(A + x.freeOuterFd hmw' hC Bw Rc i) μ y‖ < t₁ + Tm := fun x hx A hA μ y =>
    (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (hA.2.2 μ y) (RepArgs.norm_freeOuterFd_le hT hx μ y))
  exact {
    conn := hY'
    field := isFieldArg_freeOuterFd hY hRb
    sites := hD
    lt := fun x hx _ _ A hA => hlt x hx A hA
    adm := fun x hx hb hl => hadm hb hl hx.2.1
    nums := fun x hx _ _ A hA => by
      have h1 : ‖(g : ℂ) • (A + x.freeOuterFd hmw' hC Bw Rc i)‖ ≤ g * (t₁ + Tm) := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hg.le]
        exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg h0.le).2 fun μ => (pi_norm_le_iff_of_nonneg h0.le).2 fun y => (hlt x hx A hA μ y).le) hg.le
      exact (hnums x.U (x.A, x.K, x.ψ, RepArgs.second (T := walkSeq S n mw hmw' hC) x) _ (h1.trans hrs)).mono (mul_le_mul_of_nonneg_left h1 hCb)
    rows := hrows
    arg := fun x hx => hx.2.1 }

end Ranged

end CoreLean.WilsonLoop

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedUnit
  RetainedGauge RetainedSmallField RetainedVariational WalkFamilies

section Layer

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {j : ℕ} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {rM : ℝ} {F : WalkNums} {hj : n < 𝒢.S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
  {γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {P ι : Type*}

variable {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
  {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {O : StepObjs hG rM F (S := 𝒢.S) hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {Λ₀ : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {Q : Finset (scaleGrid 𝒢.S n).Idx → Prop}
  {T : Finset (FinerIdx hj.le)} {f : FinerIdx hj.le → Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ}
  {hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)} {w : Site (SequenceAverages.N0 𝒢.S) → ℝ} {Tb : Finset ι}
  {τ : ScaleForms N (SequenceAverages.N0 𝒢.S) → P → RepArgs N (SequenceAverages.N0 𝒢.S) j → ι → BoundaryTerm N 𝒢.S n hj.le}
  {Sb Bw : Set (Bd 𝒢.S n)} {Y₀ D₀ : Finset (Site (SequenceAverages.N0 𝒢.S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 𝒢.S))}
  {An : Finset (Site (SequenceAverages.N0 𝒢.S))} {Yt Ys : Set 𝒢.Tr} {i : Fin j}
  {𝒟 : ScaleForms N (SequenceAverages.N0 𝒢.S) → P → Set (RepArgs N (SequenceAverages.N0 𝒢.S) j)} {t n' γ₀ Tm t₁ ε₂ : ℝ}

omit [CompactSpace G.carrier] in
/-- **The arguments with a free outer field are arguments of the layer potential of `Y'`**: the sum of the inner and the outer field is below the threshold `ε^f`. -/
theorem isLayerArg_freeOuterFd {g εf : ℝ} {D : Set (RepArgs N (SequenceAverages.N0 𝒢.S) j)} {Fl : ScaleForms N (SequenceAverages.N0 𝒢.S)} {Rc R : Set (Bd 𝒢.S n)} {Y' : Set 𝒢.Tr}
    (hg : 0 < g) (hT : 0 ≤ Tm) (hβ : 0 ≤ 𝒢.Q.βd) (ht₁ : 0 < t₁) (hR : R ⊆ 𝒢.bs) (hRc : Rc ⊆ 𝒢.bs)
    (h1 : tilde 𝒢.S 𝒢.side Y' ∩ latSupport 𝒢.S 𝒢.Wp ⊆ Yt) (h2 : tilde 𝒢.S 𝒢.side Y' ∩ latSupport 𝒢.S 𝒢.Wp ⊆ Ys)
    (hD : ∀ y, 𝒢.S.ef y ∈ tilde 𝒢.S 𝒢.side Y' → y ∈ 𝒢.Wp → y ∈ D₀)
    (hY : ∀ b ∈ Rc, b ∈ Bw → (fineRec hmw' hC b).2 ∈ Y₀) (hRb : ∀ b ∈ Rc, b ∈ Bw → fineRec hmw' hC b ∈ Rb i) (hεf : g * (t₁ + Tm) ≤ εf) :
    IsLayerArg (𝒢 := 𝒢) Y' t n' γ₀ g εf Y₀ D₀ Rb An Fl (freeArgs hG 𝒢.S hmw' hC Yt Ys 𝒢.Q.βd t n' γ₀ Tm Bw i D) (fun x => x.freeOuterFd hmw' hC Bw Rc i) R t₁ where
  field := isFieldArg_freeOuterFd hY hRb
  sites := hD
  bonds := hR
  arg _ hx _ _ := hx.2.1.mono hβ h1 h2
  fld x hx hb hl B hB := by
    refine ⟨fun μ y h => ?_, fun μ y => ?_, ?_⟩
    · exact (congrArg₂ (· + ·) (hB.2.1 μ y fun h' => h (hR h')) (RepArgs.freeOuterFd_eq_zero fun h' => h (hRc h'))).trans (add_zero 0)
    · exact (G.lieCSubmodule hG).add_mem (G.lie_subset_lieC (hB.1 μ y)) ((isFieldArg_freeOuterFd (D := D₀) (An := An) (F := Fl) hY hRb).mem x hx hb hl μ y)
    · refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ hg) hεf
      have h0 : 0 < t₁ + Tm := by linarith only [hT, ht₁]
      exact (pi_norm_lt_iff h0).2 fun μ => (pi_norm_lt_iff h0).2 fun y =>
        (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (hB.2.2 μ y) (RepArgs.norm_freeOuterFd_le hT hx μ y))

/-- **The parts of the potentials of a step at a free outer field** of a size of at most `T`, with the numbers of `StepParts.of_boundedArgs` for `T` in the place of the bound of the field `σ(r, h)`. -/
theorem StepParts.of_freeArgs (hT0 : 0 ≤ Tm) (hβ : 0 ≤ 𝒢.Q.βd) (ht₁ : 0 < t₁) (hbs : 𝒢.bs = bStarO 𝒢.S n) (hSb : Sb ⊆ 𝒢.bs)
    (hreads : ∀ Fl p Y, Meets Λ₀ Y → Q Y → ReadsClass 𝒢 𝒞.T (gset 𝒢.S n Y) (𝒟 Fl p))
    (hzt : ∀ Y, Cubes.IsConn Y → Q Y → tilde 𝒢.S 𝒢.side (gset 𝒢.S n Y) ∩ latSupport 𝒢.S 𝒢.Wp ⊆ Yt)
    (hzs : ∀ Y, Cubes.IsConn Y → Q Y → tilde 𝒢.S 𝒢.side (gset 𝒢.S n Y) ∩ latSupport 𝒢.S 𝒢.Wp ⊆ Ys)
    (hsites : ∀ Y, Cubes.IsConn Y → Q Y → ∀ y, 𝒢.S.ef y ∈ tilde 𝒢.S 𝒢.side (gset 𝒢.S n Y) → y ∈ 𝒢.Wp → y ∈ D₀)
    (hwalk : ∀ Y, Cubes.IsConn Y → Q Y → ∀ z, 𝒢.S.ef z ∈ gset 𝒢.S n Y → z ∈ walkZone O.hD F.RW → z ∈ D₀)
    (hstart : ∀ Y, Cubes.IsConn Y → Q Y → ∀ b : Bd 𝒢.S n, levelPoint 𝒢.S n b.2 ∈ gset 𝒢.S n Y → (fineRec hmw' hC b).2 ∈ Y₀)
    (hbonds : ∀ Y, Cubes.IsConn Y → Q Y → ∀ b : Bd 𝒢.S n, levelPoint 𝒢.S n b.2 ∈ gset 𝒢.S n Y → fineRec hmw' hC b ∈ Rb i)
    (hεf : 𝒞.g * (t₁ + Tm) ≤ 𝔫.εf)
    (hadm : ∀ Y, Cubes.IsConn Y → Q Y → ∀ {x : RepArgs N (SequenceAverages.N0 𝒢.S) j}, x.IsBase G → x.LieForms G → IsStepArg hG 𝒢.S Yt Ys 𝒢.Q.βd t n' γ₀ x.U x.A x.K x.ψ x.p →
      WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β) (𝒢.S.ef ⁻¹' gset 𝒢.S n Y)
        (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x))
    {Cb rs : ℝ} (hCb : 0 ≤ Cb)
    (hnums : ∀ (U₁ : Config N (SequenceAverages.N0 𝒢.S))
      (v : Form1 N (SequenceAverages.N0 𝒢.S) × Form2 N (SequenceAverages.N0 𝒢.S) × Form0 N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S))
      (A : Fd N 𝒢.S n), ‖(𝒞.g : ℂ) • A‖ ≤ rs → FieldNums O (Quad.move U₁ v) 𝒞.g A (Cb * ‖(𝒞.g : ℂ) • A‖))
    (hrs : 𝒞.g * (t₁ + Tm) ≤ rs) (hrows : 16 * Real.exp (112 * κp) * (Cb * (𝒞.g * (t₁ + Tm))) ≤ c₁₂)
    (hrest : ∀ Fl p Y, Cubes.IsConn Y → Q Y →
      RangedArgs hG O Y₀ D₀ Rb An Fl (freeArgs hG 𝒢.S hmw' hC Yt Ys 𝒢.Q.βd t n' γ₀ Tm Bw i (𝒟 Fl p)) (fun x => x.freeOuterFd hmw' hC Bw (S₀ 𝒢.S n 𝒢.bs Y) i) (S₀ 𝒢.S n Sb Y) t₁ (t₁ + Tm) 𝒞.g
        (Cb * (𝒞.g * (t₁ + Tm))) Yt Ys 𝒢.Q.βd t n' γ₀ Y →
      ∃ b₃ b₄ b₅ : ℝ,
        IsArgPotential hG Y₀ D₀ Rb An Fl (freeArgs hG 𝒢.S hmw' hC Yt Ys 𝒢.Q.βd t n' γ₀ Tm Bw i (𝒟 Fl p)) (S₀ 𝒢.S n Sb Y) t₁
          (fun x B => layerPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + x.freeOuterFd hmw' hC Bw (S₀ 𝒢.S n 𝒢.bs Y) i) T
            (fun i => pairFn hG (quadPair (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x)) (f i))
            (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) Y) b₃ ∧
        IsArgPotential hG Y₀ D₀ Rb An Fl (freeArgs hG 𝒢.S hmw' hC Yt Ys 𝒢.Q.βd t n' γ₀ Tm Bw i (𝒟 Fl p)) (S₀ 𝒢.S n Sb Y) t₁
          (fun x B => weightedPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + x.freeOuterFd hmw' hC Bw (S₀ 𝒢.S n 𝒢.bs Y) i) w Y) b₄ ∧
        IsArgPotential hG Y₀ D₀ Rb An Fl (freeArgs hG 𝒢.S hmw' hC Yt Ys 𝒢.Q.βd t n' γ₀ Tm Bw i (𝒟 Fl p)) (S₀ 𝒢.S n Sb Y) t₁
          (fun x B => boundaryPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + x.freeOuterFd hmw' hC Bw (S₀ 𝒢.S n 𝒢.bs Y) i) Tb (τ Fl p x) Y) b₅ ∧
        b₃ + b₄ + b₅ ≤ ε₂ * Real.exp (-(4 / 5) * κ * dn Y)) :
    StepParts 𝔫 𝒞 O Λ₀ Q (fun _ Y x => x.freeOuterFd hmw' hC Bw (S₀ 𝒢.S n 𝒢.bs Y) i) T f hT w Tb τ Sb Y₀ D₀ Rb An
      (fun Fl p => freeArgs hG 𝒢.S hmw' hC Yt Ys 𝒢.Q.βd t n' γ₀ Tm Bw i (𝒟 Fl p)) t n' γ₀ t₁ Tm ε₂ where
  layer Fl p Y hm hQ := isLayerArg_freeOuterFd 𝒞.g_pos hT0 hβ ht₁ (fun _ hb => hSb hb.1) (fun _ hb => hb.1) (hzt Y hm.1 hQ) (hzs Y hm.1 hQ) (hsites Y hm.1 hQ)
    (fun b hb _ => hstart Y hm.1 hQ b hb.2.1) (fun b hb _ => hbonds Y hm.1 hQ b hb.2.1) hεf
  reads Fl p Y hm hQ := (hreads Fl p Y hm hQ).mono fun _ hx => hx.1
  zero Fl p Y x _ μ y h := RepArgs.freeOuterFd_eq_zero h
  le Fl p Y x hx _ _ μ y := RepArgs.norm_freeOuterFd_le hT0 hx μ y
  rest Fl p Y hY hQ := hrest Fl p Y hY hQ (rangedArgs_freeOuterFd (Rc := S₀ 𝒢.S n 𝒢.bs Y) hY 𝒞.g_pos hT0 ht₁ (fun b hb _ => hstart Y hY hQ b hb.2.1)
    (fun b hb _ => hbonds Y hY hQ b hb.2.1) (hwalk Y hY hQ) (hadm Y hY hQ) hCb hnums hrs hrows)

end Layer

end CoreLean.WilsonLoop

end
