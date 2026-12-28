module

public import CoreLean.WilsonLoop.Core.ReachCauchy
public import CoreLean.WilsonLoop.Core.BoundaryCounts

@[expose] public section

/-!
# The potentials of the boundary terms

`prop:boundary-potentials` (Core, `BALABAN_CORE.tex`). A term `τ` has a domain `X ∈ 𝐃_j`, `j ≤ n`, a support, on which its
function `Φ_τ` reads the form of the move, and the number `i(τ)` of the last layer which the support meets. It is *near*
if the support has a distance of at least `(d₀ + 2L^n)a₀` from `Ω_{n+1}`; the form is then smaller by the factor
`e^{-δ₅d₀/(2L^n)}`, of which one half is used for the radius of the function on the inner part of its support, the bonds of
the boundary field and the anchors, and the other half for the counts. If it is not near, its domain is long, `d_j(X) ≥ 6L^{n+1-j}`.

* `BoundaryTerm`, `boundaryPot`: the terms with the links of their supports, and the potentials `𝐕_𝐁(Y)`.
* `BoundarySetting`: the hypotheses.
* `BoundarySetting.norm_boundaryPot_le`, `BoundarySetting.norm_boundaryPot_le_rate`: the bound `eq:boundary-potentials`.
* `BoundarySetting.sum_boundaryPot`: the identity (iii).
-/

open scoped Classical Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A : Form1 N (nn (hS S) S.mT S.k n)} {V : Config N (SequenceAverages.N0 S)} {A' : Form1 N (SequenceAverages.N0 S)}
  {α Bb : ℝ}

/-- **A function of the forms with a smaller radius on an inner set**: it is holomorphic and bounded by `K` at the forms
with values in `𝔤^c` whose numbers on `X` are at most `h < t_*` and on `Xs` at most `hE`. -/
structure GuardedFam (hG : G.LieInput) (S : SeqDom) (X Xs : Set (Tor (ellT S.L S.mT))) (n : ℕ) (β : ℝ)
    (V : Config N (SequenceAverages.N0 S)) (ts E : ℝ) (Φ : Form1 N (SequenceAverages.N0 S) → ℂ) (K : ℝ) : Prop where
  holo : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ h < ts, FieldBounds S X n V β h H →
    FieldBounds S Xs n V β (h * E) H → AnalyticAt ℂ Φ H
  bound : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ h < ts, FieldBounds S X n V β h H →
    FieldBounds S Xs n V β (h * E) H → ‖Φ H‖ ≤ K

/-- **The estimate of Cauchy for a constituent of such a function.** -/
theorem GuardedFam.norm_cauchyConstituent_le {X Xs : Set (Tor (ellT S.L S.mT))} {β ts E K : ℝ}
    {Φ : Form1 N (SequenceAverages.N0 S) → ℂ} (hF : GuardedFam hG S X Xs n β V ts E Φ K) (hn : n ≤ S.k)
    (hVc : ∀ μ x, V μ x ∈ G.carrier) (hβ1 : β ≤ 1) {h c : ℝ} (hh : 0 < h) (hts : h < ts) (hc0 : 0 ≤ c)
    {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ ν x, H ν x ∈ G.lieC) (hHb : FieldBounds S X n V β h H)
    (hHs : FieldBounds S Xs n V β (h * E) H) {ζ : Site (SequenceAverages.N0 S) → ℝ} (hζ : ZetaBounds S X n c ζ)
    (hζs : ZetaBounds S Xs n c ζ) :
    ‖cauchyConstituent Φ ζ H‖ ≤ K / ((ts - h) / ((1 + 3 * c) * h)) := by
  have key : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ τ : ℂ, ‖τ‖ < (ts - h) / ((1 + 3 * c) * h) → ∃ h' < ts,
      FieldBounds S X n V β h' (scaleForm (fun x => (t : ℂ) + τ * ζ x) H) ∧
        FieldBounds S Xs n V β (h' * E) (scaleForm (fun x => (t : ℂ) + τ * ζ x) H) := fun t ht τ hτ => by
    have ht1 : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
    refine ⟨1 * h + ‖τ‖ * ((1 + 3 * c) * h), ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ (by positivity)] at hτ
      linarith only [hτ]
    · rw [FieldFam.scaleForm_eq]
      exact (hHb.smul ht1).add ((hHb.zeta hn hVc hβ1 hc0 hζ).smul le_rfl)
    · rw [FieldFam.scaleForm_eq]
      refine ((hHs.smul ht1).add ((hHs.zeta hn hVc hβ1 hc0 hζs).smul le_rfl)).mono_h (le_of_eq ?_)
      ring
  refine CoreLean.WilsonLoop.norm_cauchyConstituent_le (div_pos (sub_pos.2 hts) (by positivity)) (fun t ht τ hτ => ?_) fun t ht τ hτ => ?_
  · obtain ⟨h', h1, h2, h3⟩ := key t ht τ (mem_ball_zero_iff.1 hτ)
    have h4 := hF.holo _ (FieldFam.scaleForm_mem hH hG _) h' h1 h2 h3
    have h5 : AnalyticAt ℂ (fun τ : ℂ => scaleForm (fun x => (t : ℂ) + τ * ζ x) H) τ := by
      have e2 : (fun τ : ℂ => scaleForm (fun x => (t : ℂ) + τ * ζ x) H) = fun τ : ℂ => (t : ℂ) • H + τ • zetaField S ζ H :=
        funext fun τ => FieldFam.scaleForm_eq _ _
      rw [e2]
      exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have h6 : AnalyticAt ℂ (Φ ∘ fun τ : ℂ => scaleForm (fun x => (t : ℂ) + τ * ζ x) H) τ := AnalyticAt.comp h4 h5
    exact h6.differentiableAt.differentiableWithinAt
  · obtain ⟨h', h1, h2, h3⟩ := key t ht τ hτ
    exact hF.bound _ (FieldFam.scaleForm_mem hH hG _) h' h1 h2 h3

/-- **A boundary term as a function of the form of the move**: its domain `X = idx` of a scale `j ≤ n`, the set `dom` of
the points at whose sites `Φ` reads the form, the part `inner` of it
which holds the bonds of the boundary field and the anchors, the cubes `nat` of `π_n` which contain `dom`, the last layer `lay`, and the
links of the cubes of `nat` to the centre `X̂`. -/
structure BoundaryTerm (N : ℕ) [NeZero N] (S : SeqDom) (n : ℕ) (hn : n ≤ S.k) where
  idx : FinerIdx hn
  dom : Set (Tor (ellT S.L S.mT))
  inner : Set (Tor (ellT S.L S.mT))
  nat : Finset (scaleGrid S n).Idx
  lay : ℕ
  Φ : Form1 N (SequenceAverages.N0 S) → ℂ
  P : (scaleGrid S n).Idx → ℕ
  Pc : ℕ
  Dc : ℕ
  isConn : Cubes.IsConn idx.2
  dom_subset : ∀ x, S.ef x ∈ dom → S.ef x ∈ gset S n nat
  inner_subset : inner ⊆ dom
  hat_subset : idx.hat ⊆ nat
  lay_le : lay ≤ n
  Pc_le : Pc ≤ 70 * Dc
  P_le : ∀ q ∈ nat, P q ≤ Pc
  link : ∀ q ∈ nat, ∃ W ⊆ nat, Cubes.IsConn W ∧ q ∈ W ∧ (W ∩ idx.hat).Nonempty ∧ W.card ≤ P q + 1
  le_card : ∀ W, Cubes.IsConn W → (W ∩ activeCubes S n).Nonempty → ∀ q ∈ W ∩ nat, 70 < P q → Dc ≤ W.card
  reads : FormReads dom Φ

/-- The term with its cubes and the functions of the cubes of the step. -/
def BoundaryTerm.reachTerm {hn : n ≤ S.k} (τ : BoundaryTerm N S n hn) :
    ReachTerm N S n (Fin 4 → Fin (StepCubes.stepQ S n)) (StepCubes.stepZeta S n) (stepSupp S n) where
  X := τ.idx.hat
  Yn := τ.nat
  Φ := τ.Φ
  𝒢 := stepActive S n τ.nat
  P := τ.P
  Pc := τ.Pc
  Dc := τ.Dc
  isConn := CubeGrid.IsConn.cover (side_dvd τ.idx.1) τ.isConn
  subset := τ.hat_subset
  Pc_le := τ.Pc_le
  P_le := τ.P_le
  link := τ.link
  le_card := τ.le_card
  reads _ _ h := τ.reads _ _ fun μ x hx => h μ x (τ.dom_subset x hx)
  sum_eq _ hx := sum_stepActive hn τ.nat hx

/-- **The potentials `𝐕_𝐁(Y; q, A)` of the boundary terms.** -/
def boundaryPot (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (q : Quad (TT) N) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) {ι : Type*} (T : Finset ι) (τ : ι → BoundaryTerm N S n hj.le)
    (Y : Finset (scaleGrid S n).Idx) : ℂ :=
  reachCauchyPot O q g A T (fun i => (τ i).reachTerm) (mem_stepSupp hj.le) Y

/-- The factor `e^{-δ₅d₀/(4L^n)}` of the near terms, the square root of the decay of the field over the distance `d₀`. -/
def nearFactor (S : SeqDom) (n : ℕ) (F : WalkNums) (d₀ : ℕ) : ℝ :=
  Real.exp (-(1 / 4 * (F.δ / 4 / 2) * ((d₀ : ℝ) / (S.L : ℝ) ^ n)))

/-- **The hypotheses of `prop:boundary-potentials`**: the pair of the quadruple `q = Quad.move U' v` has the configuration
`e^{ia₀A'}V` on the supports; the functions `Φ_τ` are holomorphic and at most `w_τ e^{-κd_j(X)}` at the forms with numbers
less than `t_*`, on the inner sets `t_* e^{-δ₅d₀/(4L^n)}`; `2L³η₀ ≤ η < t_*`; the near terms satisfy the hypothesis of `lem:boundary-geometry`(iv) with the numbers
`N_i`, and the others are long and have weights of at most `B₀`. -/
structure BoundarySetting (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (U' : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) (V : Config N (SequenceAverages.N0 S)) (A' : Form1 N (SequenceAverages.N0 S))
    (α : ℝ) {ι : Type*} (T : Finset ι) (τ : ι → BoundaryTerm N S n hj.le) (near : ι → Prop) (w : ι → ℝ) (d₀ : ℕ)
    (Nc : Fin (n + 1) → ℝ) (κ B₀ Bb η ts cζ : ℝ) (Y : Finset (scaleGrid S n).Idx) : Prop where
  data : ∀ i ∈ T, (τ i).idx.hat ⊆ Y → FieldData O U' v g A (τ i).idx.hat (Y \ (τ i).idx.hat)
  nums : FieldNums O (Quad.move U' v) g A Bb
  L11 : 11 ≤ S.L
  β_le : F.β ≤ 1
  Lω : (S.L : ℝ) ^ 3 * layerOmega S mw F ≤ 1
  V_mem : ∀ μ x, V μ x ∈ G.carrier
  α_nonneg : 0 ≤ α
  α_le : 6 * (S.L : ℝ) ^ 3 * α ≤ 1
  pair : ∀ i ∈ T, PairOver (n := n) (mw := mw) (hmw' := hmw') (hC := hC) (Quad.move U' v).U V A' α
    (RetainedSmallField.fineSet S (τ i).dom)
  layer : ∀ i ∈ T, ∀ x ∈ RetainedSmallField.fineSet S (τ i).dom, oldScale S n mw hmw' hC x ≤ (τ i).lay
  term : ∀ i ∈ T, GuardedFam hG S (τ i).dom (τ i).inner n F.β V ts (nearFactor S n F d₀) (τ i).Φ (w i * Real.exp (-(κ * (τ i).idx.size)))
  w_nonneg : ∀ i ∈ T, 0 ≤ w i
  η_pos : 0 < η
  η_lt : η < ts
  η₀_le : 2 * (S.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η
  cζ_nonneg : 0 ≤ cζ
  zeta : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S n)) X, ZetaBounds S X n cζ (StepCubes.stepZeta S n k)
  d₀_pos : 0 < d₀
  ball : ∀ x, ∀ z ∈ S.Ω (n + 1), dist x z < ((d₀ + S.L ^ n : ℕ) : ℝ) * eta S.L S.k → x ∈ S.Ω n
  near_dist : ∀ i ∈ T, near i → ∀ x ∈ RetainedSmallField.fineSet S (τ i).dom, ∀ z ∈ S.Ω (n + 1),
    ((d₀ + 2 * S.L ^ n : ℕ) : ℝ) * eta S.L S.k ≤ dist (S.ef x) z
  inner_dist : ∀ i ∈ T, ∀ x ∈ RetainedSmallField.fineSet S (τ i).inner, ∀ z ∈ S.Ω (n + 1),
    ((d₀ + 2 * S.L ^ n : ℕ) : ℝ) * eta S.L S.k ≤ dist (S.ef x) z
  near_count : ∀ (i : Fin (n + 1)) (Δ : (FinerIdx.grid hj.le i).Idx),
    ∑ t ∈ T.filter near with max (τ t).lay (τ t).idx.1 = (i : ℕ) ∧
      Δ ∈ CubeGrid.cover (FinerIdx.grid hj.le (τ t).idx.1) (FinerIdx.grid hj.le i) (τ t).idx.2,
        w t * Real.exp (-((kappaC + 1) * (τ t).idx.size)) ≤ Nc i
  far_size : ∀ i ∈ T, ¬ near i → 6 * (S.L : ℝ) ^ (n + 1 - ((τ i).idx.1 : ℕ)) ≤ (τ i).idx.size
  far_inj : ∀ i ∈ T, ∀ i' ∈ T, ¬ near i → ¬ near i' → (τ i).idx = (τ i').idx → i = i'
  far_w : ∀ i ∈ T, ¬ near i → w i ≤ B₀
  B₀_nonneg : 0 ≤ B₀

variable {ι : Type*} {T : Finset ι} {τ : ι → BoundaryTerm N S n hj.le} {near : ι → Prop} {w : ι → ℝ} {d₀ : ℕ}
  {Nc : Fin (n + 1) → ℝ} {κ B₀ η ts cζ : ℝ} {Y : Finset (scaleGrid S n).Idx}

namespace BoundarySetting

variable (h : BoundarySetting O U' v g A V A' α T τ near w d₀ Nc κ B₀ Bb η ts cζ Y)
include h

/-- The factor of the layers. -/
theorem factor_mem (e : ℕ) : 0 < ((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ e ∧ ((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ e ≤ 1 := by
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have h1 : 0 < (S.L : ℝ) ^ 3 * layerOmega S mw F := mul_pos (pow_pos hL0 3) (Real.exp_pos _)
  exact ⟨pow_pos h1 e, pow_le_one₀ h1.le h.Lω⟩

/-- `0 < e^{-δ₅d₀/(4L^n)} ≤ 1`. -/
theorem nearFactor_mem : 0 < nearFactor S n F d₀ ∧ nearFactor S n F d₀ ≤ 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)⟩
  have := h.nums.δ_pos
  positivity

/-- The decay of the field over the distance `d₀` is the square of the factor. -/
theorem decay_le : Real.exp (-(1 / 2 * (F.δ / 4 / 2) * ((d₀ : ℝ) / (S.L : ℝ) ^ n))) ≤
    nearFactor S n F d₀ * nearFactor S n F d₀ := by
  unfold nearFactor
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 (le_of_eq ?_)
  ring

theorem η₀_nonneg : 0 ≤ 2 * (S.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb := by
  have h1 := h.nums.C₁₉_nonneg
  have h2 := h.nums.c1
  have h3 := h.nums.Bb_nonneg
  unfold FieldNums.η₀; positivity

/-- **The field on the inner set of a term** carries the further factor of the distance. -/
theorem fieldBounds_inner {i : ι} (hi : i ∈ T) (hY : (τ i).idx.hat ⊆ Y) {p : (scaleGrid S n).Idx → ℂ}
    (hp : ∀ Δ, ‖p Δ‖ < Real.exp κp) :
    FieldBounds S (τ i).inner n V F.β (η * (((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ (n - (τ i).lay - 1) *
      if near i then nearFactor S n F d₀ else 1) * nearFactor S n F d₀)
      (rangedField O (Quad.move U' v) g A (τ i).idx.hat (Y \ (τ i).idx.hat) p) := by
  have hε := (h.factor_mem (n - (τ i).lay - 1)).1.le
  obtain ⟨hE0, hE1⟩ := h.nearFactor_mem
  have hsub : ∀ {x}, x ∈ RetainedSmallField.fineSet S (τ i).inner → x ∈ RetainedSmallField.fineSet S (τ i).dom :=
    fun hx => (τ i).inner_subset hx
  have hp2 := h.pair i hi
  refine (rangedField_pairBounds_far (h.data i hi hY) h.nums h.L11 h.β_le h.Lω (fun μ x => G.unitary _ (h.V_mem μ x))
    (τ i).lay_le (fun x hx => h.layer i hi x (hsub hx)) h.α_nonneg h.α_le
    ⟨fun μ y h1 h2 => hp2.eq μ y (hsub h1) (hsub h2), fun μ y h1 h2 => hp2.sup μ y (hsub h1) (hsub h2),
      fun μ κ y h1 h2 h3 h4 => hp2.grad μ κ y (hsub h1) (hsub h2) (hsub h3) (hsub h4)⟩
    hp h.d₀_pos h.ball (h.inner_dist i hi)).mono_h ?_
  have h2 := mul_le_mul_of_nonneg_left h.decay_le (mul_nonneg h.η₀_nonneg hε)
  have h3 : nearFactor S n F d₀ * nearFactor S n F d₀ ≤ (if near i then nearFactor S n F d₀ else 1) * nearFactor S n F d₀ := by
    split_ifs
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right hE1 hE0.le
  have h4 : 0 ≤ ((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ (n - (τ i).lay - 1) *
      ((if near i then nearFactor S n F d₀ else 1) * nearFactor S n F d₀) :=
    mul_nonneg hε ((mul_nonneg hE0.le hE0.le).trans h3)
  have h5 := mul_le_mul_of_nonneg_right h.η₀_le h4
  have h6 := mul_le_mul_of_nonneg_left h3 (mul_nonneg h.η₀_nonneg hε)
  refine le_trans (le_of_eq ?_) (h2.trans (h6.trans (le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_))))) <;> ring

/-- **The field on the support of a term.** -/
theorem fieldBounds {i : ι} (hi : i ∈ T) (hY : (τ i).idx.hat ⊆ Y) {p : (scaleGrid S n).Idx → ℂ}
    (hp : ∀ Δ, ‖p Δ‖ < Real.exp κp) :
    FieldBounds S (τ i).dom n V F.β (η * (((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ (n - (τ i).lay - 1) *
      if near i then nearFactor S n F d₀ else 1))
      (rangedField O (Quad.move U' v) g A (τ i).idx.hat (Y \ (τ i).idx.hat) p) := by
  have hε := (h.factor_mem (n - (τ i).lay - 1)).1.le
  split_ifs with hnear
  · refine (rangedField_pairBounds_far (h.data i hi hY) h.nums h.L11 h.β_le h.Lω (fun μ x => G.unitary _ (h.V_mem μ x))
      (τ i).lay_le (h.layer i hi) h.α_nonneg h.α_le (h.pair i hi) hp h.d₀_pos h.ball (h.near_dist i hi hnear)).mono_h ?_
    have h1 := mul_le_mul_of_nonneg_right h.η₀_le (mul_nonneg hε h.nearFactor_mem.1.le)
    refine le_trans ?_ h1
    have h2 := mul_le_mul_of_nonneg_left h.decay_le (mul_nonneg h.η₀_nonneg hε)
    refine le_trans (le_of_eq ?_) (h2.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h.nearFactor_mem.1.le
      h.nearFactor_mem.2) (mul_nonneg h.η₀_nonneg hε))) |>.trans (le_of_eq ?_) <;> ring
  · refine (rangedField_pairBounds (h.data i hi hY) h.nums h.L11 h.β_le h.Lω (fun μ x => G.unitary _ (h.V_mem μ x))
      (τ i).lay_le (h.layer i hi) h.α_nonneg h.α_le (h.pair i hi) hp).mono_h ?_
    rw [← mul_assoc, mul_one]
    exact mul_le_mul_of_nonneg_right h.η₀_le hε

/-- The factor of a term lies in `(0, 1]`. -/
theorem weight_mem (i : ι) : 0 < ((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ (n - (τ i).lay - 1) *
      (if near i then nearFactor S n F d₀ else 1) ∧
    ((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ (n - (τ i).lay - 1) * (if near i then nearFactor S n F d₀ else 1) ≤ 1 := by
  obtain ⟨h1, h2⟩ := h.factor_mem (n - (τ i).lay - 1)
  obtain ⟨h3, h4⟩ := h.nearFactor_mem
  split_ifs
  · exact ⟨mul_pos h1 h3, mul_le_one₀ h2 h3.le h4⟩
  · rw [mul_one]; exact ⟨h1, h2⟩

theorem analyticAt {i : ι} (hi : i ∈ T) (hY : (τ i).idx.hat ⊆ Y) {p : (scaleGrid S n).Idx → ℂ}
    (hp : ∀ Δ, ‖p Δ‖ < Real.exp κp) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    AnalyticAt ℂ (τ i).Φ ((t : ℂ) • rangedField O (Quad.move U' v) g A (τ i).idx.hat (Y \ (τ i).idx.hat) p) := by
  have ht1 : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  exact (h.term i hi).holo _ (fun ν x => (G.lieCSubmodule hG).smul_mem _ (rangedField_mem_lieC O _ g A _ _ p ν x)) _
    (by rw [one_mul]; exact (mul_le_of_le_one_right h.η_pos.le (h.weight_mem i).2).trans_lt h.η_lt)
    ((h.fieldBounds hi hY hp).smul ht1) (((h.fieldBounds_inner hi hY hp).smul ht1).mono_h (le_of_eq (by ring)))

/-- **The bound of a constituent** (`prop:boundary-potentials`(ii)), with the factors of its layers and of its distance. -/
theorem norm_constituent_le {i : ι} (hi : i ∈ T) (hY : (τ i).idx.hat ⊆ Y) {p : (scaleGrid S n).Idx → ℂ}
    (hp : ∀ Δ, ‖p Δ‖ < Real.exp κp) (k : Fin 4 → Fin (StepCubes.stepQ S n)) :
    ‖cauchyConstituent (τ i).Φ (StepCubes.stepZeta S n k)
        (rangedField O (Quad.move U' v) g A (τ i).idx.hat (Y \ (τ i).idx.hat) p)‖ ≤
      (1 + 3 * cζ) * η / (ts - η) * ((((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ (n - (τ i).lay - 1) *
        if near i then nearFactor S n F d₀ else 1) * (w i * Real.exp (-(κ * (τ i).idx.size)))) := by
  obtain ⟨hε0, hε1⟩ := h.weight_mem i
  set ε := ((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ (n - (τ i).lay - 1) * (if near i then nearFactor S n F d₀ else 1) with hε
  have hηε : 0 < η * ε := mul_pos h.η_pos hε0
  have hK : 0 ≤ w i * Real.exp (-(κ * (τ i).idx.size)) := mul_nonneg (h.w_nonneg i hi) (Real.exp_pos _).le
  have hc : 0 < 1 + 3 * cζ := by linarith only [h.cζ_nonneg]
  have h1 := (h.term i hi).norm_cauchyConstituent_le hj.le h.V_mem h.β_le hηε
    ((mul_le_of_le_one_right h.η_pos.le hε1).trans_lt h.η_lt) h.cζ_nonneg
    (rangedField_mem_lieC O _ g A _ _ p) (h.fieldBounds hi hY hp) (h.fieldBounds_inner hi hY hp) (h.zeta k _) (h.zeta k _)
  refine h1.trans ?_
  have h2 : ts - η ≤ ts - η * ε := by
    have := mul_le_of_le_one_right h.η_pos.le hε1
    linarith only [this]
  have h3 := sub_pos.2 h.η_lt
  rw [div_div_eq_mul_div, mul_comm, mul_div_right_comm]
  calc (1 + 3 * cζ) * (η * ε) / (ts - η * ε) * (w i * Real.exp (-(κ * (τ i).idx.size))) ≤
      (1 + 3 * cζ) * (η * ε) / (ts - η) * (w i * Real.exp (-(κ * (τ i).idx.size))) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) h3 h2) hK
    _ = _ := by ring

/-- The sum over the near terms (`eq:boundary-potentials-sum`, `eq:boundary-geometry`). -/
theorem sum_near_le {κ₁ : ℝ} (hκ₁ : kappaC + 1 ≤ κ₁) :
    ∑ i ∈ T.filter near with (τ i).idx.hat ⊆ Y, ((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ (n - (τ i).lay - 1) *
        (w i * Real.exp (-(κ₁ * (τ i).idx.size))) ≤
      Y.card * ∑ i : Fin (n + 1), (S.L : ℝ) ^ (4 * (n - (i : ℕ))) *
        ((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ (n - (i : ℕ) - 1) * Nc i := by
  have hω := h.factor_mem 1
  rw [pow_one] at hω
  refine (Finset.sum_le_sum fun i hi => ?_).trans (sum_boundary_count_le (T := T.filter near) (idx := fun i => (τ i).idx)
    (fun i _ => (τ i).isConn) (lay := fun i => (τ i).lay) (fun i _ => (τ i).lay_le)
    (w := fun i => w i * Real.exp (-((kappaC + 1) * (τ i).idx.size)))
    (fun i hi => mul_nonneg (h.w_nonneg i (Finset.mem_filter.1 hi).1) (Real.exp_pos _).le) h.near_count hω.1.le hω.2 Y)
  have hiT := (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).1
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (h.w_nonneg i hiT))
    (h.factor_mem _).1.le
  exact mul_le_mul_of_nonneg_right hκ₁ (τ i).idx.size_nonneg

/-- The sum over the other terms (`eq:boundary-geometry-far`). -/
theorem sum_far_le {κ₁ : ℝ} (hκ₁ : kappaC + 5 ≤ κ₁) :
    ∑ i ∈ T.filter (fun i => ¬ near i) with (τ i).idx.hat ⊆ Y, w i * Real.exp (-(κ₁ * (τ i).idx.size)) ≤
      Y.card * PolymerGrid.D7 * B₀ := by
  have hinj : Set.InjOn (fun i => (τ i).idx) (T.filter fun i => ¬ near i : Finset ι) := fun i hi i' hi' he => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi)
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hi')
    exact h.far_inj i h1 i' h3 h2 h4 he
  have h1 := sum_far_count_le (T := (T.filter fun i => ¬ near i).image fun i => (τ i).idx) (fun i hi => by
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
      exact (τ t).isConn) (fun i hi => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
      exact h.far_size t (Finset.mem_filter.1 ht).1 (Finset.mem_filter.1 ht).2) hκ₁ Y
  rw [Finset.filter_image, Finset.sum_image (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 h.B₀_nonneg)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hi).1
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (h.far_w i h2 h3) (Real.exp_pos _).le

/-- **`eq:boundary-potentials`** (`prop:boundary-potentials`(v)), with the numbers `N_i` of the counts. -/
theorem norm_boundaryPot_le (hY : Cubes.IsConn Y) {κ' : ℝ} (hκ' : 0 ≤ κ') (hκ : kappaC + 5 + κ' ≤ κ)
    (hκκ : 71 * (18 * κ' + 1) ≤ κp - 1) :
    ‖boundaryPot O (Quad.move U' v) g A T τ Y‖ ≤ 2 ^ 26 * ((1 + 3 * cζ) * η / (ts - η)) *
      (nearFactor S n F d₀ * ∑ i : Fin (n + 1), (S.L : ℝ) ^ (4 * (n - (i : ℕ))) *
          ((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ (n - (i : ℕ) - 1) * Nc i + PolymerGrid.D7 * B₀) *
        Real.exp (-((κ' - 2) * linearSize S n (gset S n Y))) := by
  set c₀ := (1 + 3 * cζ) * η / (ts - η) with hc₀
  set ε : ι → ℝ := fun i => ((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ (n - (τ i).lay - 1) *
    (if near i then nearFactor S n F d₀ else 1) with hε
  set sN := ∑ i : Fin (n + 1), (S.L : ℝ) ^ (4 * (n - (i : ℕ))) *
    ((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ (n - (i : ℕ) - 1) * Nc i with hsN
  have hc₀0 : 0 ≤ c₀ := div_nonneg (mul_nonneg (by linarith only [h.cζ_nonneg]) h.η_pos.le) (sub_pos.2 h.η_lt).le
  have hD7 : (0 : ℝ) < PolymerGrid.D7 := PolymerGrid.D7_pos
  obtain ⟨hE0, hE1⟩ := h.nearFactor_mem
  have h1 := norm_reachCauchyPot_le (O := O) (g := g) (A := A) (T := T) (hS₀ := mem_stepSupp hj.le)
    (τ := fun i => (τ i).reachTerm) hY (U₁ := U') (v₁ := v) (fun i hi hX => h.data i hi hX)
    (fun i hi hX p hp t ht => h.analyticAt hi hX hp ht)
    (Bd := fun i => c₀ * (ε i * (w i * Real.exp (-(κ * (τ i).idx.size)))))
    (fun i hi hX k _ p hp => h.norm_constituent_le hi hX hp k) hκ' hκκ
  refine h1.trans ?_
  -- the functions of the cubes of the step which do not vanish on `Y`
  have hact : ∀ i, (((τ i).reachTerm.𝒢.filter fun k => (Y ∩ stepSupp S n k).Nonempty).card : ℝ) ≤ 4 ^ 4 * Y.card := fun i => by
    have h2 : ((τ i).reachTerm.𝒢.filter fun k => (Y ∩ stepSupp S n k).Nonempty) ⊆ stepActive S n Y := fun k hk => by
      obtain ⟨c, hc⟩ := (Finset.mem_filter.1 hk).2
      obtain ⟨hcY, hck⟩ := Finset.mem_inter.1 hc
      obtain ⟨x, hx, hxk⟩ := (Finset.mem_filter.1 hck).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, x, gset_mono (Finset.singleton_subset_iff.2 hcY) hx, hxk⟩
    exact_mod_cast (Finset.card_le_card h2).trans (card_stepActive_le hj.le Y)
  -- one term
  have hone : ∀ i ∈ T, (((τ i).reachTerm.𝒢.filter fun k => (Y ∩ stepSupp S n k).Nonempty).card : ℝ) *
      (c₀ * (ε i * (w i * Real.exp (-(κ * (τ i).idx.size))))) * Real.exp (κ' * linearSize S n (gset S n (τ i).reachTerm.X)) ≤
      4 ^ 4 * Y.card * c₀ * (ε i * (w i * Real.exp (-((κ - κ') * (τ i).idx.size)))) := fun i hi => by
    have h2 := (τ i).idx.linSize_hat_le (τ i).isConn
    have h3 : Real.exp (κ' * linearSize S n (gset S n (τ i).reachTerm.X)) ≤ Real.exp (κ' * (τ i).idx.size) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h2 hκ')
    have h4 : 0 ≤ c₀ * (ε i * (w i * Real.exp (-(κ * (τ i).idx.size)))) :=
      mul_nonneg hc₀0 (mul_nonneg (h.weight_mem i).1.le (mul_nonneg (h.w_nonneg i hi) (Real.exp_pos _).le))
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hact i) h4) h3 (Real.exp_pos _).le (by positivity)).trans_eq ?_
    have h5 : Real.exp (-((κ - κ') * (τ i).idx.size)) = Real.exp (-(κ * (τ i).idx.size)) * Real.exp (κ' * (τ i).idx.size) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h5]; ring
  -- the sum over the terms
  have hsum : ∑ i ∈ T with (τ i).idx.hat ⊆ Y, ε i * (w i * Real.exp (-((κ - κ') * (τ i).idx.size))) ≤
      Y.card * (nearFactor S n F d₀ * sN + PolymerGrid.D7 * B₀) := by
    have h2 := h.sum_near_le (κ₁ := κ - κ') (by linarith only [hκ])
    have h3 := h.sum_far_le (κ₁ := κ - κ') (by linarith only [hκ])
    rw [← Finset.sum_filter_add_sum_filter_not _ near, Finset.filter_filter, Finset.filter_filter]
    rw [Finset.filter_filter] at h2 h3
    have h4 := mul_le_mul_of_nonneg_left h2 hE0.le
    rw [Finset.mul_sum] at h4
    have h5 : ∑ i ∈ T with (τ i).idx.hat ⊆ Y ∧ near i, ε i * (w i * Real.exp (-((κ - κ') * (τ i).idx.size))) ≤
        nearFactor S n F d₀ * (Y.card * sN) := by
      refine le_trans (le_of_eq ?_) h4
      refine Finset.sum_congr (Finset.filter_congr fun i _ => and_comm) fun i hi => ?_
      have hn := (Finset.mem_filter.1 hi).2.1
      simp only [hε, ite_eq_left hn]
      ring
    have h6 : ∑ i ∈ T with (τ i).idx.hat ⊆ Y ∧ ¬ near i, ε i * (w i * Real.exp (-((κ - κ') * (τ i).idx.size))) ≤
        Y.card * PolymerGrid.D7 * B₀ := by
      refine le_trans ?_ h3
      rw [Finset.filter_congr fun i _ => (and_comm : (τ i).idx.hat ⊆ Y ∧ ¬ near i ↔ _)]
      refine Finset.sum_le_sum fun i hi => ?_
      exact mul_le_of_le_one_left (mul_nonneg (h.w_nonneg i (Finset.mem_filter.1 hi).1) (Real.exp_pos _).le) (h.weight_mem i).2
    refine (add_le_add h5 h6).trans_eq ?_
    ring
  have hB : 0 ≤ nearFactor S n F d₀ * sN + PolymerGrid.D7 * B₀ := by
    refine add_nonneg (mul_nonneg hE0.le (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity)
      (h.factor_mem _).1.le) ?_)) (mul_nonneg hD7.le h.B₀_nonneg)
    exact (Finset.sum_nonneg fun t ht => mul_nonneg (h.w_nonneg t (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).1)
      (Real.exp_pos _).le).trans (h.near_count i 0)
  have hcard : (Y.card : ℝ) ≤ 2 ^ 9 * Real.exp (linearSize S n (gset S n Y)) := by
    have h4 := CubeGrid.card_le_two_pow_nine_mul (stepGrid S hj.le) hY
    rw [linSize_stepGrid hj.le hY] at h4
    refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [add_comm]; exact Real.add_one_le_exp _
  have hcard2 : (Y.card : ℝ) * Y.card ≤ 2 ^ 18 * Real.exp (2 * linearSize S n (gset S n Y)) := by
    refine (mul_le_mul hcard hcard (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    have : Real.exp (2 * linearSize S n (gset S n Y)) =
        Real.exp (linearSize S n (gset S n Y)) * Real.exp (linearSize S n (gset S n Y)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  have h7 : ∑ i ∈ T with (τ i).reachTerm.X ⊆ Y, (((τ i).reachTerm.𝒢.filter fun k => (Y ∩ stepSupp S n k).Nonempty).card : ℝ) *
      (c₀ * (ε i * (w i * Real.exp (-(κ * (τ i).idx.size))))) * Real.exp (κ' * linearSize S n (gset S n (τ i).reachTerm.X)) ≤
      4 ^ 4 * c₀ * (2 ^ 18 * Real.exp (2 * linearSize S n (gset S n Y))) * (nearFactor S n F d₀ * sN + PolymerGrid.D7 * B₀) := by
    refine (Finset.sum_le_sum fun i hi => hone i (Finset.mem_filter.1 hi).1).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard2
      (by positivity : 0 ≤ 4 ^ 4 * c₀)) hB)
    ring
  refine (mul_le_mul_of_nonneg_left h7 (Real.exp_pos _).le).trans_eq ?_
  have h8 : Real.exp (-((κ' - 2) * linearSize S n (gset S n Y))) =
      Real.exp (-(κ' * linearSize S n (gset S n Y))) * Real.exp (2 * linearSize S n (gset S n Y)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h8]; ring

/-- **`eq:boundary-potentials`** with the rate of the Core: for `κ ≥ 5(κ_c + 7)` and `κ₁ ≥ 2¹⁰κ`, and `2η ≤ t_*`. -/
theorem norm_boundaryPot_le_rate (hY : Cubes.IsConn Y) (hκ : 5 * (kappaC + 7) ≤ κ) (hκp : 2 ^ 10 * κ ≤ κp)
    (hη : 2 * η ≤ ts) :
    ‖boundaryPot O (Quad.move U' v) g A T τ Y‖ ≤ 2 ^ 27 * (1 + 3 * cζ) * (η / ts) *
      (nearFactor S n F d₀ * ∑ i : Fin (n + 1), (S.L : ℝ) ^ (4 * (n - (i : ℕ))) *
          ((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ (n - (i : ℕ) - 1) * Nc i + PolymerGrid.D7 * B₀) *
        Real.exp (-(4 / 5 * κ * linearSize S n (gset S n Y))) := by
  have hkc : 512 ≤ kappaC := by
    have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
    unfold kappaC
    linarith only [this]
  have h1 := h.norm_boundaryPot_le hY (κ' := 4 / 5 * κ + 2) (by linarith only [hκ, hkc])
    (by linarith only [hκ, hkc]) (by linarith only [hκ, hκp, hkc])
  rw [add_sub_cancel_right] at h1
  have hB : 0 ≤ nearFactor S n F d₀ * ∑ i : Fin (n + 1), (S.L : ℝ) ^ (4 * (n - (i : ℕ))) *
      ((S.L : ℝ) ^ 3 * layerOmega S mw F) ^ (n - (i : ℕ) - 1) * Nc i + PolymerGrid.D7 * B₀ := by
    refine add_nonneg (mul_nonneg h.nearFactor_mem.1.le (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by positivity)
      (h.factor_mem _).1.le) ?_)) (mul_nonneg PolymerGrid.D7_pos.le h.B₀_nonneg)
    exact (Finset.sum_nonneg fun t ht => mul_nonneg (h.w_nonneg t (Finset.mem_filter.1 (Finset.mem_filter.1 ht).1).1)
      (Real.exp_pos _).le).trans (h.near_count i 0)
  refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB) (Real.exp_pos _).le)
  have hts : 0 < ts := h.η_pos.trans h.η_lt
  have h2 : (1 + 3 * cζ) * η / (ts - η) ≤ 2 * ((1 + 3 * cζ) * (η / ts)) := by
    rw [div_le_iff₀ (sub_pos.2 h.η_lt)]
    have h3 : 1 ≤ 2 * ((ts - η) / ts) := by
      rw [← mul_div_assoc, le_div_iff₀ hts]; linarith only [hη]
    have h4 : 0 ≤ (1 + 3 * cζ) * η := mul_nonneg (by linarith only [h.cζ_nonneg]) h.η_pos.le
    calc (1 + 3 * cζ) * η ≤ (1 + 3 * cζ) * η * (2 * ((ts - η) / ts)) := le_mul_of_one_le_right h4 h3
      _ = _ := by ring
  calc 2 ^ 26 * ((1 + 3 * cζ) * η / (ts - η)) ≤ 2 ^ 26 * (2 * ((1 + 3 * cζ) * (η / ts))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end BoundarySetting

/-- **The identity** (`prop:boundary-potentials`(iii)), the hypotheses holding on the torus. -/
theorem BoundarySetting.sum_boundaryPot (h : BoundarySetting O U' v g A V A' α T τ near w d₀ Nc κ B₀ Bb η ts cζ Finset.univ)
    (hκ : 1 ≤ κp) :
    ∑ Y ∈ Cubes.domains (scaleCells S n), boundaryPot O (Quad.move U' v) g A T τ Y =
      ∑ i ∈ T, ((τ i).Φ (rangedField O (Quad.move U' v) g A (τ i).idx.hat (Finset.univ \ (τ i).idx.hat) fun _ => 1) -
        (τ i).Φ 0) :=
  sum_reachCauchyPot (O := O) (g := g) (A := A) (T := T) (hS₀ := mem_stepSupp hj.le)
    (τ := fun i => (τ i).reachTerm) (U₁ := U') (v₁ := v) hκ (fun i hi => h.data i hi (Finset.subset_univ _))
    (fun i hi p hp t ht => h.analyticAt hi (Finset.subset_univ _) hp ht) (fun i hi k _ p hp =>
      h.norm_constituent_le hi (Finset.subset_univ _) hp k)

end CoreLean.WilsonLoop

end
