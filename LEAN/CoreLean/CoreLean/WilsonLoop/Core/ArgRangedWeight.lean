module

public import CoreLean.WilsonLoop.Core.ArgRanged
public import CoreLean.WilsonLoop.Core.ArgWeight
public import CoreLean.FBoxBound
public import CoreLean.SS1
public import CoreLean.WilsonLoop.Core.MovedAverageBond

@[expose] public section

/-!
# The potential of the coupling weight at the arguments of a step

Core, `prop:weighted-potentials`, `prop:inner-pairs`.

* `IsStepArg.hs_plaq_config_le`: the plaquettes of the configuration `e^{ia₀A'}U` of an argument, `|𝐔(∂p) - 1| ≤ (t + 10 n') (a₀/a(x))²` (`cor:moved-plaquette`).
* `RangedArgs.weightSetting`, `RangedArgs.weight`: the potential of the weight with the domain `Y'`; the bounds of the argument are used at the sites where the weight does not vanish.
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

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Plaquette

variable {Yt Ys : Set (Tor (ellT S.L S.mT))} {βd t n' γ₀ : ℝ} {x : RepArgs N (SequenceAverages.N0 S) j}
  (h : IsStepArg hG S Yt Ys βd t n' γ₀ x.U x.A x.K x.ψ x.p)
include h

omit [NeZero N] in
/-- The form of an argument on the bonds at a site with the bounds. -/
theorem IsStepArg.a0_mul_norm_le {y : Site (SequenceAverages.N0 S)} (hy : y ∈ RetainedSmallField.fineSet S Ys) (μ : Fin 4) : SequenceAverages.a0 S * ‖x.A μ y‖ ≤ n' := by
  have h1 := (h.vector y hy).1
  have h2 := mul_le_mul (a0_le_spacing (S := S) y) (norm_le_pi_norm (fun μ => x.A μ y) μ) (norm_nonneg _) (vectorBlockSpacing_pos S y).le
  exact h2.trans h1

/-- **The plaquettes of the configuration of an argument** (`cor:moved-plaquette`): `|𝐔(∂p) - 1| ≤ (t + 10 n') (a₀/a(x))²` for a plaquette `p` at `x`, if the gauge field and
the form have the bounds at `p`. -/
theorem IsStepArg.hs_plaq_config_le (hU : ∀ μ y, x.U μ y ∈ G.carrier) (ht : 0 ≤ t) (hn : 0 ≤ n') (hts : Real.sqrt N * t ≤ 1 / 512) (hns : n' ≤ 1 / 512)
    {y : Site (SequenceAverages.N0 S)} {μ ν : Fin 4} (hμν : μ ≠ ν) (hsY : PlaqIn (RetainedSmallField.fineSet S Ys) μ ν y) (hp : PlaqIn (RetainedSmallField.fineSet S Yt) μ ν y) :
    hs (((CoreLean.plaq (x.config (PairConcrete.aC S)) μ ν y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤ (t + 10 * n') * (SequenceAverages.a0 S / vectorBlockSpacing S y) ^ 2 := by
  have hη := SequenceAverages.a0_pos S
  have ha := a0_le_spacing (S := S) y
  have ha0 := vectorBlockSpacing_pos S y
  obtain ⟨a, hae⟩ : ∃ a, a = vectorBlockSpacing S y := ⟨_, rfl⟩
  have hv := h.vector y hsY.1
  have hP := h.plaq μ ν y hμν hp
  rw [← hae] at ha ha0 hv hP ⊢
  have hA : ∀ ρ, a * ‖x.A ρ y‖ + a ^ 2 * ‖MovedPlaquette.Dcov x.U x.A (SequenceAverages.a0 S) μ ν y‖ ≤ n' ∧
      a * ‖x.A ρ y‖ + a ^ 2 * ‖MovedPlaquette.Dcov x.U x.A (SequenceAverages.a0 S) ν μ y‖ ≤ n' := fun ρ => by
    have k1 := mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ => x.A μ y) ρ) ha0.le
    exact ⟨(add_le_add_left k1 _).trans (hv.2 μ ν hsY), (add_le_add_left k1 _).trans (hv.2 ν μ (RetainedSmallField.plaqIn_swap hsY))⟩
  -- the form on the opposite bond of the plaquette, from its value at `y` and its gradient
  have key : ∀ μ' ν' : Fin 4, a * ‖x.A ν' y‖ + a ^ 2 * ‖MovedPlaquette.Dcov x.U x.A (SequenceAverages.a0 S) μ' ν' y‖ ≤ n' →
      a * ‖x.A ν' (y + unit _ μ')‖ ≤ n' := fun μ' ν' hb => by
    have hη' : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
    have e : Ad (x.U μ' y) (x.A ν' (y + unit _ μ')) = x.A ν' y + ((SequenceAverages.a0 S : ℝ) : ℂ) • MovedPlaquette.Dcov x.U x.A (SequenceAverages.a0 S) μ' ν' y := by
      unfold MovedPlaquette.Dcov
      rw [smul_smul, mul_inv_cancel₀ hη', one_smul]
      abel
    have e2 : ‖x.A ν' (y + unit _ μ')‖ ≤ ‖x.A ν' y‖ + SequenceAverages.a0 S * ‖MovedPlaquette.Dcov x.U x.A (SequenceAverages.a0 S) μ' ν' y‖ := by
      rw [← GaugeGroup.opNorm_Ad (hU μ' y) (x.A ν' (y + unit _ μ')), e]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le]
    have e3 := mul_le_mul_of_nonneg_left e2 ha0.le
    have e4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (norm_nonneg (MovedPlaquette.Dcov x.U x.A (SequenceAverages.a0 S) μ' ν' y))) ha0.le
    linarith only [hb, e3, e4]
  have hD : ∀ μ' ν', 0 ≤ a ^ 2 * ‖MovedPlaquette.Dcov x.U x.A (SequenceAverages.a0 S) μ' ν' y‖ := fun _ _ => by positivity
  have hA0 : ∀ ρ, 0 ≤ a * ‖x.A ρ y‖ := fun _ => by positivity
  have hAd : ∀ ρ, ∀ Z : Mat, ‖Ad (x.U ρ y) Z‖ ≤ 2 * ‖Z‖ := fun ρ Z => by
    rw [GaugeGroup.opNorm_Ad (hU ρ y)]
    linarith only [norm_nonneg Z]
  have hm := MovedPlaquette.moved_plaquette_cfg NeZero.one_le x.U x.A μ ν y hη ha ht hn (hAd μ) (hAd ν) hP
    (by linarith only [(hA μ).1, hD μ ν]) (key μ ν (hA ν).1) (key ν μ (hA μ).2) (by linarith only [(hA ν).1, hD μ ν])
    (by linarith only [(hA μ).1, hA0 μ, hn]) (by linarith only [(hA μ).2, hA0 μ, hn]) hts hns
  have h3 := hs_add_le (((CoreLean.plaq (MovedPlaquette.move x.U x.A (SequenceAverages.a0 S)) μ ν y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - ((CoreLean.plaq x.U μ ν y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat))
    (((CoreLean.plaq x.U μ ν y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1)
  rw [sub_add_sub_cancel] at h3
  refine h3.trans ((add_le_add (hm.1.trans hm.2) hP).trans_eq ?_)
  ring

end Plaquette

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]

namespace RangedArgs

variable {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {Y D : Finset (Site (SequenceAverages.N0 S))}
  {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {An : Finset (Site (SequenceAverages.N0 S))}
  {fl : ScaleForms N (SequenceAverages.N0 S)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) j)} {a : RepArgs N (SequenceAverages.N0 S) j → Fd N S n}
  {R : Set (Bd S n)} {t t' g Bb : ℝ} {Yt Ys : Set (Tor (ellT S.L S.mT))} {βd t₀ n' γ₀ : ℝ} {Y' : Finset (scaleGrid S n).Idx}
  (h : RangedArgs hG O Y D Rb An fl 𝒟 a R t t' g Bb Yt Ys βd t₀ n' γ₀ Y')
include h

/-- **The setting of the coupling weight at an argument** (`prop:weighted-potentials`): at the sites of `Y'` where the weight does not vanish, the plaquettes lie in the zone
of the bounds. -/
theorem weightSetting (hle : G.carrier ≤ G.complexified) (hLω :
    (S.L : ℝ) ^ 4 * layerOmega S F ≤ 1 / 2)
    (ht₀ : 0 ≤ t₀) (hn' : 0 ≤ n') (hs : Real.sqrt N * (t₀ + 10 * n') ≤ 1 / 512) {w : Site (SequenceAverages.N0 S) → ℝ} {βw cζ : ℝ} (hβw : 0 ≤ βw)
    (hw : ∀ i ∈ cubeTerms hj.le, i.hat ⊆ Y' → ∀ x ∈ weightSites S n mw hmw' hC i, w x ≠ 0 → x ∈ RetainedSmallField.fineSet S Ys ∧
      ∀ μ ν, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S Ys) μ ν x ∧ PlaqIn (RetainedSmallField.fineSet S Yt) μ ν x)
    (hw_le : ∀ i ∈ cubeTerms hj.le, i.hat ⊆ Y' → ∀ x ∈ weightSites S n mw hmw' hC i, |w x| ≤ ((n - i.1 : ℕ) + 1) * βw)
    (hsm : (2 + cζ) * (1 / 5 * (S.L : ℝ) ^ 2 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb) ≤ 1 / 512)
    (hcζ : 0 ≤ cζ) (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S n)) X, ZetaBounds S X n cζ (StepCubes.stepZeta S n k))
    {x : RepArgs N (SequenceAverages.N0 S) j} (hx : x ∈ 𝒟) (hb : x.IsBase G) (hl : x.LieForms G) {A : Fd N S n} (hA : A ∈ SmallFd G R t) :
    WeightSetting O x.U (x.A, x.K, x.ψ, RepArgs.second (T := TT) x) g (A + a x) w (t₀ + 10 * n') βw Bb cζ Y' := by
  have hN : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hts : Real.sqrt N * t₀ ≤ 1 / 512 := (mul_le_mul_of_nonneg_left (by linarith only [hn']) (by positivity)).trans hs
  have hns : n' ≤ 1 / 512 := by
    have h1 := (le_mul_of_one_le_left (by positivity : 0 ≤ t₀ + 10 * n') hN).trans hs
    linarith only [h1, ht₀, hn']
  exact
    { data := fun _ _ hiY => h.fieldData hle hx hb hl hA hiY
      nums := h.nums x hx hb hl A hA
      Lω := hLω
      Ad_le := fun i hi hY y hy hwy μ Z => by
        refine norm_Ad_expU_mul_le (X := ((SequenceAverages.a0 S : ℝ) : ℂ) • x.A μ y) (V := x.U μ y) ?_ (G.unitary _ (hb.U_mem μ y)) Z
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos S).le]
        exact ((h.arg x hx).a0_mul_norm_le (hw i hi hY y hy hwy).1 μ).trans (hns.trans (by norm_num))
      plaq_le := fun i hi hY y hy hwy μ ν hμν => by
        have k := hw i hi hY y hy hwy
        refine ((h.arg x hx).hs_plaq_config_le hb.U_mem ht₀ hn' hts hns hμν (k.2 μ ν hμν).1 (k.2 μ ν hμν).2).trans ?_
        have e : vectorBlockSpacing (oldSeq S n) y = sp S.L S.k i.1 := (vectorBlockSpacing_eq_sp (TT) y).trans (congrArg (sp S.L S.k) (Finset.mem_filter.1 hy).2.1)
        rw [← e]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (SequenceAverages.a0_pos S).le (vectorBlockSpacing_pos S y).le)
          (div_le_div_of_nonneg_left (SequenceAverages.a0_pos S).le (vectorBlockSpacing_pos (oldSeq S n) y) (vectorBlockSpacing_oldSeq_le S n y)) 2) (by positivity)
      w_le := hw_le
      α_nonneg := by positivity
      α_le := hs
      βw_nonneg := hβw
      small := hsm
      cζ_nonneg := hcζ
      zeta := hζ }

/-- **The potential of the coupling weight with the domain `Y'`** (`prop:weighted-potentials`): at the sites of `Y'` where the weight does not vanish, the plaquettes lie in
the zone of the bounds, and their corners are sites of `D`. -/
theorem weight (hle : G.carrier ≤ G.complexified) (hκ : 0 < κp) (hmM : 3 ≤ mw)
    (hR : IsRowsMap O g t') (hLω : (S.L : ℝ) ^ 4 * layerOmega S F ≤ 1 / 2)
    (ht₀ : 0 ≤ t₀) (hn' : 0 ≤ n') (hs : Real.sqrt N * (t₀ + 10 * n') ≤ 1 / 512) {w : Site (SequenceAverages.N0 S) → ℝ} {βw cζ : ℝ} (hβw : 0 ≤ βw)
    (hw : ∀ i ∈ cubeTerms hj.le, i.hat ⊆ Y' → ∀ x ∈ weightSites S n mw hmw' hC i, w x ≠ 0 → x ∈ RetainedSmallField.fineSet S Ys ∧
      (∀ μ ν, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S Ys) μ ν x ∧ PlaqIn (RetainedSmallField.fineSet S Yt) μ ν x) ∧ x ∈ D ∧ (∀ μ, x + unit _ μ ∈ D) ∧ ∀ μ ν, x + unit _ μ + unit _ ν ∈ D)
    (hw_le : ∀ i ∈ cubeTerms hj.le, i.hat ⊆ Y' → ∀ x ∈ weightSites S n mw hmw' hC i, |w x| ≤ ((n - i.1 : ℕ) + 1) * βw)
    (hsm : (2 + cζ) * (1 / 5 * (S.L : ℝ) ^ 2 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb) ≤ 1 / 512)
    (hcζ : 0 ≤ cζ) (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S n)) X, ZetaBounds S X n cζ (StepCubes.stepZeta S n k)) {κ' b : ℝ} (hκ' : 0 ≤ κ')
    (hκκ : 13 * (18 * κ' + 1) ≤ κp - 1)
    (hb : 2 ^ 50 * PolymerGrid.D7 * ((S.L : ℝ) ^ S.mM) ^ 4 * (S.L : ℝ) ^ 8 * βw * weightRho S cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb) *
      (Real.sqrt N * (t₀ + 10 * n') + 10 * weightRho S cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb)) * Real.exp (-((κ' - 1) * linearSize S n (gset S n Y'))) ≤ b) :
    IsArgPotential hG Y D Rb An fl 𝒟 R t (fun x B => weightedPot O (RepArgs.quad (T := TT) x) g (B + a x) w Y') b :=
  isArgPotential_weightedPot (α := t₀ + 10 * n') (βw := βw) (Bb := Bb) (cζ := cζ) (κ' := κ') hle hκ hmM hR h.field h.sites h.conn h.lt
    (fun i hi hY x hx hwx => (hw i hi hY x hx hwx).2.2)
    (fun _ hx hb hl _ hA => h.weightSetting hle hLω ht₀ hn' hs hβw (fun i hi hY x hx hwx => ⟨(hw i hi hY x hx hwx).1, (hw i hi hY x hx hwx).2.1⟩) hw_le hsm hcζ hζ hx hb hl hA)
    (fun _ hx hb hl _ hA _ _ hiY => h.rows_le hx hb hl hA hiY) hκ' hκκ hb

end RangedArgs

end CoreLean.WilsonLoop

end
