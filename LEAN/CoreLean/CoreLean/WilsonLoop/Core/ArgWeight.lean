module

public import CoreLean.WilsonLoop.Core.ArgLayer
public import CoreLean.WilsonLoop.Core.WeightedPotentials
public import CoreLean.DA4

@[expose] public section

/-!
# The potentials of the coupling weight as functions of the arguments

Core, `prop:weighted-potentials`, for the boundary terms of a step: the potentials `𝐕_w(Y; q, A)` at the quadruple of a representative, with the field `B + a(x)`. The
functions `Φ_τ(𝐇) = -A(w 1_{Q'}, e^{ia₀𝐇}𝐔)` are entire, and they are invariant under all gauge transformations.

* `weightTerm_gauge`: the functions `Φ_τ` at two configurations which are transforms of each other on the bonds of `D`.
* `isArgPotential_weightedPot`: the potentials.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

omit [NeZero N] in
/-- **The functions `Φ_τ` at two configurations which are transforms of each other** on the bonds of a set which contains the corners of
the plaquettes at the sites of `Q` at which the weight does not vanish. -/
theorem weightTerm_gauge {hn : n ≤ S.k} {i : FinerIdx hn} {D : Set (Site (SequenceAverages.N0 S))} (w : Site (SequenceAverages.N0 S) → ℝ)
    (hD : ∀ x ∈ weightSites S n mw hmw' hC i, w x ≠ 0 → x ∈ D ∧ (∀ μ, x + unit _ μ ∈ D) ∧ ∀ μ ν, x + unit _ μ + unit _ ν ∈ D) {W W' : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hW : ∀ μ x, x ∈ D → x + unit _ μ ∈ D → W' μ x = W.gauge u μ x) (H : Form1 N (SequenceAverages.N0 S)) :
    weightTerm S n mw hmw' hC w W' i (AdF1 u H) = weightTerm S n mw hmw' hC w W i H := by
  unfold weightTerm
  rw [← actionW_gauge _ (expMul _ H W) u, ← DirectAction.expMul_gauge']
  unfold actionW
  refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_)
  by_cases hx : x ∈ weightSites S n mw hmw' hC i ∧ w x ≠ 0
  · obtain ⟨h1, h2, h3⟩ := hD x hx.1 hx.2
    have e : ∀ ρ, ∀ y, y ∈ D → y + unit _ ρ ∈ D → expMul (((SequenceAverages.a0 S : ℝ)) : ℂ) (AdF1 u H) W' ρ y =
        expMul (((SequenceAverages.a0 S : ℝ)) : ℂ) (AdF1 u H) (W.gauge u) ρ y := fun ρ y hy hy' => congrArg (expU _ * ·) (hW ρ y hy hy')
    unfold actionTerm
    rw [plaq_eq, plaq_eq, e μ x h1 (h2 μ), e ν x h1 (h2 ν), e ν _ (h2 μ) (h3 μ ν), e μ _ (h2 ν) (h3 ν μ)]
  · have h0 : cutWeight S n mw hmw' hC w i x = 0 := by
      by_cases h1 : x ∈ weightSites S n mw hmw' hC i
      · exact (ite_eq_left h1).trans (not_not.1 fun h2 => hx ⟨h1, h2⟩)
      · exact ite_eq_right h1
    rw [h0, Complex.ofReal_zero, zero_mul, zero_mul]

omit [NeZero N] in
/-- The functions `Φ_τ` are holomorphic along holomorphic families of configurations and forms. -/
theorem analyticAt_weightTerm {hn : n ≤ S.k} (i : FinerIdx hn) (w : Site (SequenceAverages.N0 S) → ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : E → Config N (SequenceAverages.N0 S)} {H : E → Form1 N (SequenceAverages.N0 S)} {e₀ : E} (hW : ∀ μ y, AnalyticAt ℂ (fun e => ((W e μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) e₀)
    (hWi : ∀ μ y, AnalyticAt ℂ (fun e => (((W e μ y)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) e₀) (hH : AnalyticAt ℂ H e₀) :
    AnalyticAt ℂ (fun e => weightTerm S n mw hmw' hC w (W e) i (H e)) e₀ := by
  unfold weightTerm actionW
  refine AnalyticAt.fun_neg (Finset.analyticAt_fun_sum _ fun x _ => Finset.analyticAt_fun_sum _ fun μ _ => Finset.analyticAt_fun_sum _ fun ν _ => ?_)
  split_ifs
  · exact analyticAt_const.fun_mul (DirectAction.analyticAt_actionTerm_family _ W H e₀ hW hWi hH μ ν x)
  · exact analyticAt_const

omit [NeZero N] in
/-- The inverse of the configuration of a representative is holomorphic in the coordinates. -/
theorem RepArgs.analyticAt_config_inv {T : SeqDom} {x₀ : RepArgs N (SequenceAverages.N0 T) j} (z₀ : RepCoords hG (SequenceAverages.N0 T) j) (μ : Fin 4)
    (y : Site (SequenceAverages.N0 T)) :
    AnalyticAt ℂ (fun z => ((((x₀.ofCoords z).config (PairConcrete.aC T) μ y)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) z₀ := by
  have hA0 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 T) j => z.1) z₀ := analyticAt_fst
  have hA : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 T) j => (z.1 μ y : Mat)) z₀ :=
    ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA0 μ) y)
  have h1 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 T) j => -(Complex.I • (PairConcrete.aC T • (z.1 μ y : Mat)))) z₀ :=
    (analyticAt_const.fun_smul (analyticAt_const.fun_smul hA)).neg
  have h2 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 T) j => NormedSpace.exp (-(Complex.I • (PairConcrete.aC T • (z.1 μ y : Mat))))) z₀ :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp h1
  refine ((analyticAt_const (v := (((x₀.U μ y)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat))).mul h2).congr (Filter.Eventually.of_forall fun z => ?_)
  show _ = (((expU (Complex.I • (PairConcrete.aC T • (z.1 μ y : Mat))) * x₀.U μ y)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)
  rw [mul_inv_rev, expU_inv, Units.val_mul, expU_val]
  rfl

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {Y D : Finset (Site (SequenceAverages.N0 S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {An : Finset (Site (SequenceAverages.N0 S))}
  {fl : ScaleForms N (SequenceAverages.N0 S)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) j)} {a : RepArgs N (SequenceAverages.N0 S) j → Fd N S n}
  {R : Set (Bd S n)} {t t' g b : ℝ} {Y' : Finset (scaleGrid S n).Idx}

/-- **The potentials of the coupling weight are potentials of the arguments** (`prop:weighted-potentials`). -/
theorem isArgPotential_weightedPot (hle : G.carrier ≤ G.complexified) (hκ : 0 < κp) (hmM : 3 ≤ mw) (hR : IsRowsMap O g t') (ha : IsFieldArg hG Y D Rb An fl 𝒟 a)
    (hsub : ∀ z, S.ef z ∈ gset S n Y' → z ∈ walkZone O.hD F.RW → z ∈ D) (hY' : Cubes.IsConn Y')
    (hat : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ∀ μ y, ‖(B + a x) μ y‖ < t')
    {w : Site (SequenceAverages.N0 S) → ℝ} {α βw Bb cζ : ℝ}
    (hw : ∀ i ∈ cubeTerms hj.le, i.hat ⊆ Y' → ∀ x ∈ weightSites S n mw hmw' hC i, w x ≠ 0 → x ∈ D ∧ (∀ μ, x + unit _ μ ∈ D) ∧ ∀ μ ν, x + unit _ μ + unit _ ν ∈ D)
    (hs : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t,
      WeightSetting O x.U (x.A, x.K, x.ψ, RepArgs.second (T := TT) x) g (B + a x) w α βw Bb cζ Y')
    (h16 : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ∀ i ∈ cubeTerms hj.le, i.hat ⊆ Y' → 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y' \ i.hat))) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y' \ i.hat)))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (RepArgs.quad (T := TT) x) (B + a x))) ≤ c₁₂)
    {κ' : ℝ} (hκ' : 0 ≤ κ') (hκκ : 13 * (18 * κ' + 1) ≤ κp - 1)
    (hb : 2 ^ 50 * PolymerGrid.D7 * ((S.L : ℝ) ^ S.mM) ^ 4 * (S.L : ℝ) ^ 8 * βw * weightRho S cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb) *
      (Real.sqrt N * α + 10 * weightRho S cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb)) * Real.exp (-((κ' - 1) * linearSize S n (gset S n Y'))) ≤ b) :
    IsArgPotential hG Y D Rb An fl 𝒟 R t (fun x B => weightedPot O (RepArgs.quad (T := TT) x) g (B + a x) w Y') b := by
  refine isArgPotential_argPot (O := O) (T := (cubeTerms hj.le).attach.sigma fun i => stepActive S n i.1.natural) (Ac := Finset.univ) (X := fun c => c.1.1.hat)
    (Yn := fun c => c.1.1.natural) (P := fun _ _ => 12)
    (K := fun x c => cauchyConstituent (weightTerm S n mw hmw' hC w (RepArgs.quad (T := TT) x).U c.1.1) (StepCubes.stepZeta S n c.2)) (Y' := Y') hle hκ hmM hR ha
    hsub hat
    (fun x hx h1 h2 B hB c _ hY => (hs x hx h1 h2 B hB).data c.1.1 c.1.2 hY) (fun x hx h1 h2 B hB c _ hY => h16 x hx h1 h2 B hB c.1.1 c.1.2 hY)
    (fun x₀ W hW h₀ hz z₀ hz₀ B hB c _ hY p hp => ?_) (fun x hx h1 h2 B hB c _ hY p hp => ?_) (fun x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 B hB c _ hY p hp hfull => ?_)
    fun x hx h1 h2 B hB => ((hs x hx h1 h2 B hB).norm_weightedPot_le hY' hκ' hκκ).trans hb
  · refine analyticAt_cauchyConstituent_joint (Φ := fun z => weightTerm S n mw hmw' hC w (RepArgs.quad (T := TT) (x₀.ofCoords z)).U c.1.1) (StepCubes.stepZeta S n c.2) fun r _ => ?_
    refine analyticAt_weightTerm c.1.1 w (W := fun q : RepCoords hG (SequenceAverages.N0 S) j × Form1 N (SequenceAverages.N0 S) => (RepArgs.quad (T := TT) (x₀.ofCoords q.1)).U)
      (H := Prod.snd) (fun μ y => ?_) (fun μ y => ?_) analyticAt_snd
    · have a0 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 S) j => (((x₀.ofCoords z).config (PairConcrete.aC (TT)) μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) z₀ :=
        RepArgs.analyticAt_config (T := TT) z₀ μ y
      exact AnalyticAt.comp (f := fun q : RepCoords hG (SequenceAverages.N0 S) j × Form1 N (SequenceAverages.N0 S) => q.1) (x := (z₀, _)) a0 analyticAt_fst
    · have a0 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 S) j => ((((x₀.ofCoords z).config (PairConcrete.aC (TT)) μ y)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) z₀ :=
        RepArgs.analyticAt_config_inv (T := TT) z₀ μ y
      exact AnalyticAt.comp (f := fun q : RepCoords hG (SequenceAverages.N0 S) j × Form1 N (SequenceAverages.N0 S) => q.1) (x := (z₀, _)) a0 analyticAt_fst
  · exact analyticAt_cauchyConstituent _ fun r _ => analyticAt_weightTerm c.1.1 w (W := fun _ => _) (H := id) (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_const) analyticAt_id
  · refine cauchyConstituent_transform (StepCubes.stepZeta S n c.2) (AdF1 u) (AdF1_scaleForm u) fun r _ => Filter.Eventually.of_forall fun τ => ?_
    exact weightTerm_gauge (D := {z | z ∈ D}) w (hw c.1.1 c.1.2 hY) (fun μ y h1 h2 => RepArgs.Rel.quad_U (T := TT) k10 h1 h2) _

end CoreLean.WilsonLoop

end
