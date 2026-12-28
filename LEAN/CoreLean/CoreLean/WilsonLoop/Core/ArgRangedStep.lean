module

public import CoreLean.WilsonLoop.Core.ArgRanged
public import CoreLean.WilsonLoop.Core.StepLayerArg

@[expose] public section

/-!
# The ranged potentials at the arguments with the bounds of a step

Core, `lem:step-field`, `prop:inner-pairs`. The hypotheses `RangedArgs` on the form of the ranged potentials hold on the set `boundedArgs` for the part of the outer field on
the bonds in `Y'`: the sum of the inner and the outer field is below `t₁ + t^out`, where `t^out` bounds the outer field, so the rows of the source are at most
`B_𝔟 = C_𝔟 g(t₁ + t^out)`.

* `FieldNums.mono`: a larger bound `B_𝔟`.
* `rangedArgs_cutOuterFd`: the hypotheses `RangedArgs` at the arguments with the bounds of a step.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {j : ℕ} {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}

/-- The numbers of the bound of the field with a larger `B_𝔟`. -/
theorem FieldNums.mono {q : Quad (TT) N} {g : ℝ} {A : Fd N S n} {Bb Bb' : ℝ} (h : FieldNums O q g A Bb) (hB : Bb ≤ Bb') : FieldNums O q g A Bb' :=
  { h with
    Bb_nonneg := h.Bb_nonneg.trans hB
    data := fun X Z ha c => (h.data X Z ha c).trans hB }

/-- **The arguments with the bounds of a step satisfy the hypotheses of the ranged potentials with the domain `Y'`**, with the part of the outer field on a set `Rc` of bonds:
the sites of `Y'` in the zone of the walks lie in `D`, and the numbers are those of the sum of the two fields. -/
theorem rangedArgs_cutOuterFd {P : Type*} {Yt Ys : Set (Tor (ellT S.L S.mT))} {βd t n' γ₀ θ g φ₁ φ₂ ϑ t₁ : ℝ}
    {Bo Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {δ : Fin j → ℝ} {i : Fin j} {Nb : Set (Fin 4 × Site (SequenceAverages.N0 S))}
    {𝒟 : ScaleForms N (SequenceAverages.N0 S) → P → Set (RepArgs N (SequenceAverages.N0 S) j)} {f : ScaleForms N (SequenceAverages.N0 S)} {p : P}
    {Sc Tc Bw Rc R : Set (Bd S n)} {Y D An : Finset (Site (SequenceAverages.N0 S))} {Y' : Finset (scaleGrid S n).Idx} (hY' : Cubes.IsConn Y')
    (hg : 0 < g) (hδ : δ i ≤ 1 / 32) (hδ0 : 0 ≤ δ i) (hφ : 0 ≤ φ₂) (hθ : 0 ≤ θ) (ht₁ : 0 < t₁) (hBw : ∀ b ∈ Bw, fineRec hmw' hC b ∈ Bo i)
    (hY : ∀ b ∈ Rc, b ∈ Bw → (fineRec hmw' hC b).2 ∈ Y) (hRb : ∀ b ∈ Rc, b ∈ Bw → b ∈ Sc → fineRec hmw' hC b ∈ Rb i)
    (hD : ∀ z, S.ef z ∈ gset S n Y' → z ∈ walkZone O.hD F.RW → z ∈ D)
    (hadm : ∀ {x : RepArgs N (SequenceAverages.N0 (TT)) j}, x.IsBase G → x.LieForms G → IsStepArg hG S Yt Ys βd t n' γ₀ x.U x.A x.K x.ψ x.p →
      WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β) ((TT).ef ⁻¹' gset S n Y') x.quad)
    {Cb rs : ℝ} (hCb : 0 ≤ Cb)
    (hnums : ∀ (U₁ : Config N (SequenceAverages.N0 (TT)))
      (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
      (A : Fd N S n), ‖(g : ℂ) • A‖ ≤ rs → FieldNums O (Quad.move U₁ v) g A (Cb * ‖(g : ℂ) • A‖))
    (hrs : g * (t₁ + (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i))) ≤ rs)
    (hrows : 16 * Real.exp (112 * κp) * (Cb * (g * (t₁ + (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i))))) ≤ c₁₂) :
    RangedArgs hG O Y D Rb An f (boundedArgs hG S Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 f p) (fun x => x.cutOuterFd hG hmw' hC g ϑ Sc Tc Bw Rc i f) R t₁
      (t₁ + (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i))) g (Cb * (g * (t₁ + (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i))))) Yt Ys βd t n' γ₀ Y' := by
  have hg' : 0 ≤ g⁻¹ := (inv_pos.2 hg).le
  have h0 : 0 < t₁ + (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)) := by positivity
  -- the sum of the two fields
  have hlt : ∀ x ∈ boundedArgs hG S Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 f p, ∀ A ∈ SmallFd G R t₁, ∀ μ y,
      ‖(A + x.cutOuterFd hG hmw' hC g ϑ Sc Tc Bw Rc i f) μ y‖ < t₁ + (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)) := fun x hx A hA μ y =>
    (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le (hA.2.2 μ y) (norm_cutOuterFd_le hg hδ hδ0 hφ hθ hBw hx μ y))
  exact {
    conn := hY'
    field := isFieldArg_of_boundedArgs hg hδ hBw hY hRb
    sites := hD
    lt := fun x hx _ _ A hA => hlt x hx A hA
    adm := fun x hx hb hl => hadm hb hl hx.2.2.1
    nums := fun x hx _ _ A hA => by
      have h1 : ‖(g : ℂ) • (A + x.cutOuterFd hG hmw' hC g ϑ Sc Tc Bw Rc i f)‖ ≤ g * (t₁ + (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i))) := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hg.le]
        exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg h0.le).2 fun μ => (pi_norm_le_iff_of_nonneg h0.le).2 fun y => (hlt x hx A hA μ y).le) hg.le
      exact (hnums x.U (x.A, x.K, x.ψ, RepArgs.second (T := TT) x) _ (h1.trans hrs)).mono (mul_le_mul_of_nonneg_left h1 hCb)
    rows := hrows
    arg := fun x hx => hx.2.2.1 }

end CoreLean.WilsonLoop

end
