module

public import CoreLean.WilsonLoop.Core.ArgFieldData
public import CoreLean.WilsonLoop.Core.ArgOldRTerms
public import CoreLean.WilsonLoop.Core.StepArgAdmissible

@[expose] public section

/-!
# The ranged potentials at the arguments of a step

Core, `lem:step-field`, `cor:layer-r-potentials`, `prop:inner-pairs`. The three ranged potentials of a step (the old `𝐑`-terms, the weight, the old boundary terms) are
formed with one form at the arguments of a set `𝒟`; the hypotheses on this form are collected in `RangedArgs`.

* `IsStepArg.pairOver`: the configuration of an argument is `e^{ia₀A'}U`, and the numbers of `A'` are at most `n'` on the set on which the argument has the bounds.
* `RangedArgs.oldRTerms`: the potential of the old `𝐑`-terms with the domain `Y'`; the terms with a centre outside `Y'` do not contribute, and nothing is supposed on them.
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
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

omit [NeZero N] in
/-- **The configuration of an argument is a gauge field and a form with the numbers `n'`** on every set on which the argument has the bounds of a step: the units of the
old sequence are at most those of the sequence of the step. -/
theorem IsStepArg.pairOver {Yt Ys : Set (Tor (ellT S.L S.mT))} {βd t n' γ₀ : ℝ} {x : RepArgs N (SequenceAverages.N0 S) j}
    (h : IsStepArg hG S Yt Ys βd t n' γ₀ x.U x.A x.K x.ψ x.p) {X : Set (Site (SequenceAverages.N0 S))} (hX : X ⊆ RetainedSmallField.fineSet S Ys) :
    PairOver (n := n) (mw := mw) (hmw' := hmw') (hC := hC) (RepArgs.quad (T := TT) x).U x.U x.A n' X where
  eq _ _ _ _ := rfl
  sup μ y hy _ := by
    have h1 := (h.vector y (hX hy)).1
    have h2 := mul_le_mul (vectorBlockSpacing_oldSeq_le S n y) (norm_le_pi_norm (fun μ => x.A μ y) μ) (norm_nonneg _) (vectorBlockSpacing_pos S y).le
    exact h2.trans h1
  grad μ κ y hy h3 h4 h5 := by
    have h1 := (h.vector y (hX hy)).2 κ μ ⟨hX hy, hX h3, hX h4, hX h5⟩
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (vectorBlockSpacing_pos (oldSeq S n) y).le (vectorBlockSpacing_oldSeq_le S n y) 2)
      (norm_nonneg (Transports.gradU (PairConcrete.aC S) x.U x.A (κ, μ) y))
    exact h2.trans ((le_add_of_nonneg_left (mul_nonneg (vectorBlockSpacing_pos S y).le (norm_nonneg _))).trans h1)

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]

variable (hG) in
/-- **The hypotheses on the form of the ranged potentials with the domain `Y'`** at the arguments of `𝒟`: the outer field `a` is a field of the arguments, the sum of the two
fields is below `t'`; the quadruple is an argument of the walks on `Y'`; the rows of the source are at most `B_𝔟`; and the arguments have the bounds of a step. -/
structure RangedArgs (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (Y D : Finset (Site (SequenceAverages.N0 S)))
    (Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))) (An : Finset (Site (SequenceAverages.N0 S))) (fl : ScaleForms N (SequenceAverages.N0 S))
    (𝒟 : Set (RepArgs N (SequenceAverages.N0 S) j)) (a : RepArgs N (SequenceAverages.N0 S) j → Fd N S n) (R : Set (Bd S n)) (t t' g Bb : ℝ)
    (Yt Ys : Set (Tor (ellT S.L S.mT))) (βd ts n' γ₀ : ℝ) (Y' : Finset (scaleGrid S n).Idx) : Prop where
  conn : Cubes.IsConn Y'
  field : IsFieldArg hG Y D Rb An fl 𝒟 a
  sites : ∀ z, S.ef z ∈ gset S n Y' → z ∈ walkZone O.hD F.RW → z ∈ D
  lt : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ∀ μ y, ‖(B + a x) μ y‖ < t'
  adm : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
    ((TT).ef ⁻¹' gset S n Y') (RepArgs.quad (T := TT) x)
  nums : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, FieldNums O (RepArgs.quad (T := TT) x) g (B + a x) Bb
  rows : 16 * Real.exp (112 * κp) * Bb ≤ c₁₂
  arg : ∀ x ∈ 𝒟, IsStepArg hG S Yt Ys βd ts n' γ₀ x.U x.A x.K x.ψ x.p

namespace RangedArgs

variable {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {Y D : Finset (Site (SequenceAverages.N0 S))}
  {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {An : Finset (Site (SequenceAverages.N0 S))}
  {fl : ScaleForms N (SequenceAverages.N0 S)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) j)} {a : RepArgs N (SequenceAverages.N0 S) j → Fd N S n}
  {R : Set (Bd S n)} {t t' g Bb : ℝ} {Yt Ys : Set (Tor (ellT S.L S.mT))} {βd t₀ n' γ₀ : ℝ} {Y' : Finset (scaleGrid S n).Idx}
  (h : RangedArgs hG O Y D Rb An fl 𝒟 a R t t' g Bb Yt Ys βd t₀ n' γ₀ Y')
include h

theorem fieldData (hle : G.carrier ≤ G.complexified) {x : RepArgs N (SequenceAverages.N0 S) j} (hx : x ∈ 𝒟) (hb : x.IsBase G) (hl : x.LieForms G)
    {A : Fd N S n} (hA : A ∈ SmallFd G R t) {X₀ : Finset (scaleGrid S n).Idx} (hX : X₀ ⊆ Y') :
    FieldData O x.U (x.A, x.K, x.ψ, RepArgs.second (T := TT) x) g (A + a x) X₀ (Y' \ X₀) :=
  RepArgs.fieldData hle hb hl (h.nums x hx hb hl A hA) h.rows hX (h.adm x hx hb hl)

theorem rows_le {x : RepArgs N (SequenceAverages.N0 S) j} (hx : x ∈ 𝒟) (hb : x.IsBase G) (hl : x.LieForms G)
    {A : Fd N S n} (hA : A ∈ SmallFd G R t) {X₀ : Finset (scaleGrid S n).Idx} (hX : X₀ ⊆ Y') :
    16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X₀)) (gT (Y' \ X₀))) (fun _ => 1)
      (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X₀)) (gT (Y' \ X₀)))
        (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (RepArgs.quad (T := TT) x) (A + a x))) ≤ c₁₂ :=
  rowsNorm_le_of_nums (h.nums x hx hb hl A hA) h.rows
    ((h.adm x hx hb hl).mono (preimage_mono (gset_mono (Finset.union_subset hX Finset.sdiff_subset))))

/-- **The setting of the old `𝐑`-terms at an argument** (`cor:layer-r-potentials`), for terms with the centre in `Y'`. -/
theorem layerSetting (hle : G.carrier ≤ G.complexified) (hL : 11 ≤ S.L) (hβ : F.β ≤ 1) (hLω :
    (S.L : ℝ) ^ 3 * layerOmega S F ≤ 1) (hn' : 0 ≤ n')
    (hn1 : 6 * (S.L : ℝ) ^ 3 * n' ≤ 1) {T : Finset (FinerIdx hj.le)} {f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ}
    {𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))} {κ η ts cζ : ℝ} {ϱ : Fin (n + 1) → ℝ}
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) (hϱ : ∀ i, 0 ≤ ϱ i) (ho : ∀ i ∈ T, IsOldTerm G i.dom (𝔇 i) (f i) (ϱ i.1 * Real.exp (-(κ * i.size))))
    (hYs : ∀ i ∈ T, i.dom ⊆ Ys) {lay : FinerIdx hj.le → ℕ} (hlay : ∀ i ∈ T, lay i ≤ n)
    (hold : ∀ i ∈ T, ∀ x ∈ RetainedSmallField.fineSet S i.dom, oldScale S n mw hmw' hC x ≤ lay i)
    (hη0 : 0 < η) (hη : η < ts) (hη₀ : 2 * (S.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    (hcζ : 0 ≤ cζ) (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S n)) X, ZetaBounds S X n cζ (StepCubes.stepZeta S n k))
    {x : RepArgs N (SequenceAverages.N0 S) j} (hx : x ∈ 𝒟) (hb : x.IsBase G) (hl : x.LieForms G) (hm : ∀ i ∈ T, x ∈ moveRead hG i.dom n F.β ts (𝔇 i))
    {A : Fd N S n} (hA : A ∈ SmallFd G R t) :
    LayerSetting O x.U (x.A, x.K, x.ψ, RepArgs.second (T := TT) x) g (A + a x) x.U x.A n' T (fun i => pairFn hG (quadPair (RepArgs.quad (T := TT) x)) (f i)) lay
      κ Bb η ts cζ ϱ Y' where
  data _ _ hiY := h.fieldData hle hx hb hl hA hiY
  nums := h.nums x hx hb hl A hA
  L11 := hL
  β_le := hβ
  Lω := hLω
  V_mem := hb.U_mem
  α_nonneg := hn'
  α_le := hn1
  pair i hi := (h.arg x hx).pairOver (preimage_mono (hYs i hi))
  lay_le := hlay
  layer := hold
  isConn i hi := (hT i hi).1
  reads i hi := (hT i hi).2.formReads_pairFn hG _
  term i hi := Eq.mpr (congrArg (fun q => FormFam hG S i.dom n F.β x.U ts (pairFn hG q (f i)) (ϱ i.1 * Real.exp (-(κ * i.size)))) (quadPair_quad x))
    (formFam_of_moveRead (ho i hi) hle hb hl (hm i hi))
  ϱ_nonneg := hϱ
  η_pos := hη0
  η_lt := hη
  η₀_le := hη₀
  cζ_nonneg := hcζ
  zeta := hζ

/-- **The potential of the old `𝐑`-terms with the domain `Y'`** (`cor:layer-r-potentials`). The conditions on the terms are asked for the centres in `Y'` only: the sites of
the domain are sites of `D` with the bounds of the forms; the blocks of the old sequence there have scales at most `lay i`; the arguments lie in the set `moveRead` of the
domain of the term. -/
theorem oldRTerms (hle : G.carrier ≤ G.complexified) (hκ : 0 < κp) (hmM : 3 ≤ mw) (hR : IsRowsMap O g t') (hL : 11 ≤ S.L) (hβ : F.β ≤ 1)
    (hLω : (S.L : ℝ) ^ 3 * layerOmega S F ≤ 1) (hn' : 0 ≤ n') (hn1 : 6 * (S.L : ℝ) ^ 3 * n' ≤ 1)
        {T : Finset (FinerIdx hj.le)}
    {f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ}
    {𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))} {κ η ts cζ b : ℝ} {ϱ : Fin (n + 1) → ℝ}
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) (hϱ : ∀ i, 0 ≤ ϱ i)
    (ho : ∀ i ∈ T, i.hat ⊆ Y' → IsOldTerm G i.dom (𝔇 i) (f i) (ϱ i.1 * Real.exp (-(κ * i.size))))
    (hinv : ∀ i ∈ T, i.hat ⊆ Y' → RealInvariant G i.dom (𝔇 i) (f i)) (hdom : ∀ i ∈ T, i.hat ⊆ Y' → ∀ z ∈ RetainedSmallField.fineSet S i.dom, z ∈ D)
    (hYs : ∀ i ∈ T, i.hat ⊆ Y' → i.dom ⊆ Ys) (hm : ∀ x ∈ 𝒟, ∀ i ∈ T, i.hat ⊆ Y' → x ∈ moveRead hG i.dom n F.β ts (𝔇 i)) {lay : FinerIdx hj.le → ℕ}
    (hlay : ∀ i ∈ T, lay i ≤ n) (hold : ∀ i ∈ T, i.hat ⊆ Y' → ∀ x ∈ RetainedSmallField.fineSet S i.dom, oldScale S n mw hmw' hC x ≤ lay i)
    {ε : Fin (n + 1) → ℝ} (hε0 : ∀ j, 0 ≤ ε j) (hε : ∀ i ∈ T, ((S.L : ℝ) ^ 3 * layerOmega S F) ^
        (n - lay i - 1) ≤ ε i.1)
    (hκ₂ : 5 * (kappaC + 6) ≤ κ) (hκp : 2 ^ 10 * κ ≤ κp) (hη0 : 0 < η) (hη : 2 * η ≤ ts) (hη₀ : 2 * (S.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    (hcζ : 0 ≤ cζ) (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S n)) X, ZetaBounds S X n cζ (StepCubes.stepZeta S n k))
    (hb : 2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (η / ts) * (∑ j ∈ T.image Sigma.fst, (S.L : ℝ) ^ (4 * (n - (j : ℕ))) * ε j * ϱ j) *
      Real.exp (-(4 / 5 * κ * linearSize S n (gset S n Y'))) ≤ b) :
    IsArgPotential hG Y D Rb An fl 𝒟 R t (fun x B => layerPot O (RepArgs.quad (T := TT) x) g (B + a x) T (fun i => pairFn hG (quadPair (RepArgs.quad (T := TT) x)) (f i))
      (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) Y') b := by
  have hsub : (T.filter fun i => i.hat ⊆ Y') ⊆ T := Finset.filter_subset _ _
  have hts : 0 < ts := by linarith only [hη0, hη]
  have hY : ∀ i ∈ T.filter fun i => i.hat ⊆ Y', i.hat ⊆ Y' := fun i hi => (Finset.mem_filter.1 hi).2
  have key := isArgPotential_oldRTerms (O := O) (T := T.filter fun i => i.hat ⊆ Y') (f := f) (𝔇 := 𝔇) (α := n') (κ := κ) (Bb := Bb) (η := η) (ts := ts) (cζ := cζ) (ϱ := ϱ)
    (lay := lay) (ε := ε) (b := b) hle hκ hmM hR h.field h.sites h.lt h.conn (fun i hi => hT i (hsub hi))
    (fun i hi => ho i (hsub hi) (hY i hi)) (fun i hi => hinv i (hsub hi) (hY i hi)) (fun i hi => hdom i (hsub hi) (hY i hi))
    (fun x hx i hi => hm x hx i (hsub hi) (hY i hi))
    (fun x hx hb hl A hA => h.layerSetting hle hL hβ hLω hn' hn1 (fun i hi => hT i (hsub hi)) hϱ (fun i hi => ho i (hsub hi) (hY i hi)) (fun i hi => hYs i (hsub hi) (hY i hi))
      (fun i hi => hlay i (hsub hi)) (fun i hi => hold i (hsub hi) (hY i hi)) hη0 (by linarith only [hη0, hη]) hη₀ hcζ hζ hx hb hl (fun i hi => hm x hx i (hsub hi) (hY i hi)) hA)
    (fun x hx hb hl A hA i _ hiY => h.rows_le hx hb hl hA hiY) hε0 (fun i hi => hε i (hsub hi)) hκ₂ hκp hη (le_trans ?_ hb)
  · have e := fun (x : RepArgs N (SequenceAverages.N0 S) j) (A : Fd N S n) =>
      layerPot_filter (O := O) (RepArgs.quad (T := TT) x) g (A + a x) T (fun i => pairFn hG (quadPair (RepArgs.quad (T := TT) x)) (f i))
        (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) Y' hsub fun i hi hiY => Finset.mem_filter.2 ⟨hi, hiY⟩
    simp only [e]
    exact key
  · have h1 : ∑ j ∈ (T.filter fun i => i.hat ⊆ Y').image Sigma.fst, (S.L : ℝ) ^ (4 * (n - (j : ℕ))) * ε j * ϱ j ≤
        ∑ j ∈ T.image Sigma.fst, (S.L : ℝ) ^ (4 * (n - (j : ℕ))) * ε j * ϱ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_image hsub) fun j _ _ => mul_nonneg (mul_nonneg (by positivity) (hε0 j)) (hϱ j)
    have hD := PolymerGrid.D7_pos
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (Real.exp_pos _).le

end RangedArgs

end CoreLean.WilsonLoop

end
