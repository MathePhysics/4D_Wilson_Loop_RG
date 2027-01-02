module

public import CoreLean.WilsonLoop.Core.OperationArgumentFamily
public import CoreLean.WilsonLoop.Core.OperationFirstBoxes
public import CoreLean.WilsonLoop.Core.OperationBoxMoves
public import CoreLean.WilsonLoop.Core.OperationSecondLinkCentre
public import CoreLean.WilsonLoop.Core.OperationFlowBase
public import CoreLean.WilsonLoop.Core.OperationReadFields
public import CoreLean.WilsonLoop.Core.OperationReading
public import CoreLean.WilsonLoop.Core.OperationThirdClauses
public import CoreLean.WilsonLoop.Core.StepArgNums
public import CoreLean.WilsonLoop.Core.ThirdAnalytic
public import CoreLean.WilsonLoop.Core.ComplexGroupSegment
public import CoreLean.WilsonLoop.Core.PlainChainFar
public import CoreLean.WilsonLoop.Core.ThirdOperationFamily
public import CoreLean.WilsonLoop.Core.ZoneOperationFamily

/-!
# The old terms read the third configuration of an operation

Core, `def:term-pieces`(iii), `prop:chain-membership`(iii), `prop:membership-operation`: for small couplings the terms with the reading set in `D_*` read the third configuration at all stages and all parameters of the polydisc, at the
rotation `tκg` and at the boundary fields `eq:read-boundary-field`, and their values are holomorphic in the parameters.

* `OperationFamily.IsArgumentRotation`: the rotation `g` and the boundary field `η` of the term which is being formed, along the family of the argument.
* `OperationFamily.forSmall_reading`: the family of one stage and one point of the polydisc.
* `OperationFamily.forSmall_readsTermPiece`: the hypotheses of the pieces.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label ParamExp Label.TermPieceChain Lattices SeqDom PairConcrete SequenceAverages RetainedVariational Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

open OperationFamily

/-- The widths of the collars and the block size are large. -/
theorem forSmall_widths (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C n} _ ↦ (∀ i ≤ n, 24 ≤ C.R i) ∧ 3 * (C.L : ℝ) ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ) := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ _ _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  refine (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ one_pos 24).mono fun a C h n S _ _ _ ↦ ⟨fun i hi ↦ h.2.2.2.2 i (hi.trans S.ℓ.ord_le), ?_⟩
  have hL : C.L ≤ C.L ^ C.eM := C.L_le_M
  exact_mod_cast Nat.mul_le_mul (by norm_num : 3 ≤ 27) hL

/-! ### The composition -/

/-- The room and the radii of an operation are positive. -/
theorem forSmall_radii_pos (B : OperationBase G) : ForSmallOperations B fun {K _ _ _ _ _ C n} S ↦ 0 < S.Φ.ρ.β ∧ ∀ i ≤ n, 0 < S.Φ.ρ.ρ₀ i ∧ 0 < S.Φ.ρ.ρ₁ i := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  obtain ⟨γ₅, k₀, k₁, H⟩ := exists_gamma_radii_le T (by linarith only [h₁, h₂]) h₃ (by linarith only [h₂])
  refine ⟨γ₅, k₀, k₁, fun γ hγ hγ₅ {a C} ha n S _ _ _ ↦ ⟨by rw [S.hρ]; norm_num [StepNumbers.radii], fun i _ ↦ ?_⟩⟩
  have h := H γ hγ hγ₅ ha (le_refl (min i C.k)) (min_le_right i C.k)
  have hf' : 0 < f := one_pos.trans_le hf
  rw [S.hρ]
  exact ⟨div_pos h.1 hf', div_pos h.2.2.1 hf'⟩

/-- **One stage and one point of the polydisc** (Core, `def:term-pieces`(iii), `prop:chain-membership`(iii)): a transformation `t` and boundary fields `h`, such that the terms read the third configuration in the gauge `t` near the
parameters `s`, along the families from the real points, and along an open set of parameters. -/
theorem forSmall_reading [ConnectedSpace G.carrier] (B : OperationBase G) (Cρ : ℝ) : ∃ (e₁ : OperationConstants G B → ℕ) (ϑc : OperationConstants G B → ℝ), (∀ K, e₁ K = e₁ K.sizeFree) ∧ (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K T _ _ ϖ _ C n} S ↦ T.Cα₁ ≤ Cρ * T.Cα₀ → 32 * K.CJ * ϖ ≤ 1 → e₁ K ≤ K.e → S.HasFirstCentre S.D (ϑc K) → S.HasCentreComponents → S.HasThirdField → S.Φ.IsRegularNear S.t.1 S.hn S.A.readSites S.p.U →
    ∀ (g : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (η : ℂ → ScaleForms N C.size) (Wp : ℝ → Config N C.size), S.IsArgumentRotation g η → S.IsPlain (S.v Complex.I).f (fun x ↦ (S.v x).F.pairConfig) S.D Wp → S.IsFreshTerm →
    ∃ (t : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (h : (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ) → ScaleForms N C.size),
      (∀ᶠ s in 𝓝 S.s, S.Φ.ReadsOldTerms S.t.1 S.hn S.A.readSites (((S.v Complex.I).pieceThird S.D s).gauge t) ∧
        ∀ b : S.A.PieceReading, (∀ x : ℝ, b.member x = S.v x) → b.read S.D s = ⟨⟨fun _ ↦ t, fun _ ↦ h s⟩, S.rotation g Complex.I⟩ →
          ∀ (F : ScaleForms N C.size) (p : S.t.1.Pending), (fun l ↦ Form1.cast S.Φ.D₀.size_eq_N0 (F l)) ∈ S.Φ.fluct S.t.1.formation → (∀ l μ x, F l μ x ∈ G.lie) →
            S.Φ.IsPieceFamily S.t.1 (S.v Complex.I) b F p S.A.readSites (fun x : ℝ ↦ S.rotation g x) (fun x : ℝ ↦ S.readField (Wp x) (η x) x) S.D s) ∧
      ∃ O : Set (Fin 3 → (C.pi n S.ℓ.ord_le).Idx → ℂ), IsOpen O ∧ S.s ∈ O ∧ ∀ (F : ScaleForms N C.size) (p : S.t.1.Pending), (fun l ↦ Form1.cast S.Φ.D₀.size_eq_N0 (F l)) ∈ S.Φ.fluct S.t.1.formation → (∀ l μ x, F l μ x ∈ G.lie) →
        S.t.1.ReadsAlong S.Φ.c S.Φ.Sp S.A.readSites O (fun s ↦ ((S.v Complex.I).pieceThird S.D s).gauge t) (fun _ ↦ t * S.rotation g Complex.I) h F p := by
  obtain ⟨κr, hκr, hκrb, e₁, ϑr, he₁, hϑr, hfield⟩ := forSmall_readFields B
  obtain ⟨ϑf, hϑf, hfamily⟩ := forSmall_thirdFamily B Cρ hκr hκrb
  refine ⟨e₁, fun K ↦ min (ϑr K) (ϑf K), he₁, fun K ↦ lt_min (hϑr K) (hϑf K), ?_⟩
  refine (((((forSmall_thirdAnalytic B).and hfield).and hfamily).and (forSmall_widths B)).and (forSmall_radii_pos B)).mono ?_
  intro K T f c ϖ a C n S ⟨⟨⟨⟨hana, hfld⟩, hfam⟩, ⟨hR24, hRM⟩⟩, ⟨hβ₀, hρ₀⟩⟩ hCρ hϖ he hfc hcomp hthird hUn g η Wp hg hWp hfresh
  obtain ⟨hc, hcr, hκ, hκr'⟩ := hana hthird
  have hfld := hfld he (hfc.mono (min_le_left _ _)) hthird
  have hfam := hfam hCρ hϖ (hfc.mono (min_le_right _ _)) hcomp hthird
  obtain _ | n := n
  · exact hfresh.elim
  have hfresh' : S.IsFreshStep := hfresh
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT)), ∀ i, Ω i = C.toScales.toTorus (S.ℓ.Ω i) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT)), Y = C.toScales.toTorus (S.A.readSites ∩ S.ℓ.support) := ⟨_, rfl⟩
  obtain ⟨U, W, F, w, hU, hUl, hUτ, ha, hr, hW, hwn⟩ := hfam Ω Y hΩ hY
  obtain ⟨h, hha, hh₀, hhr, hrot⟩ := hfld g η Wp hg hWp hfresh w (fun y hy x ↦ (ha y hy).2.2 x) (hr.mono fun _ h ↦ h.2.2) hwn
  -- the transformation, the rotation, and the line
  obtain ⟨t, ht⟩ : ∃ t : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, t = S.readGauge w := ⟨_, rfl⟩
  obtain ⟨r, hrdef⟩ : ∃ r : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, r = S.rotation g := ⟨_, rfl⟩
  obtain ⟨line, hline⟩ : ∃ line : (Fin 3 → (C.pi (n + 1) S.ℓ.ord_le).Idx → ℂ) × ℂ → (Fin 3 → (C.pi (n + 1) S.ℓ.ord_le).Idx → ℂ) × ℂ, line = fun q ↦ (pieceParameterLine q.1 q.2, q.2) := ⟨_, rfl⟩
  have hlc : Continuous line := by
    rw [hline]
    refine Continuous.prodMk (continuous_pi fun j ↦ continuous_pi fun a ↦ ?_) continuous_snd
    change Continuous fun q : (Fin 3 → (C.pi (n + 1) S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ ((q.1 j a).re : ℂ) + ((q.1 j a).im : ℂ) * q.2
    fun_prop
  have hla (s : Fin 3 → (C.pi (n + 1) S.ℓ.ord_le).Idx → ℂ) (z : ℂ) : AnalyticAt ℂ (fun z ↦ line (s, z)) z := by
    rw [hline]
    exact (AnalyticAt.pi fun j ↦ AnalyticAt.pi fun a ↦ analyticAt_pieceParameterLine s z j a).prod analyticAt_id
  have hcut (W : Finset (Site C.size)) {f : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {z : ℂ} (hf : ∀ x, AnalyticAt ℂ (fun z ↦ (f z x : Matrix (Fin N) (Fin N) ℂ)) z) (x : Site C.size) :
      AnalyticAt ℂ (fun z ↦ (cutRot W (f z) x : Matrix (Fin N) (Fin N) ℂ)) z := by
    unfold cutRot
    split_ifs
    exacts [hf x, analyticAt_const]
  have hta (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (x : Site C.size) : AnalyticAt ℂ (fun z ↦ (t z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    rw [ht]
    exact hcut _ (ha y hy).2.2 x
  have hra (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (x : Site C.size) : AnalyticAt ℂ (fun z ↦ (r z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    rw [hrdef]
    by_cases hx : x ∈ S.gaugeSites
    · refine ((hκ y hy x hx).mul ((hg.analytic y hy).1 x)).congr (.of_forall fun z ↦ ?_)
      have e : S.rotation g z x = S.argGauge z x * g z x := cutRot_of_mem hx
      exact ((congrArg Units.val e).trans (Units.val_mul _ _)).symm
    · refine (analyticAt_const (v := (1 : Matrix (Fin N) (Fin N) ℂ))).congr (.of_forall fun z ↦ ?_)
      have e : S.rotation g z x = 1 := ite_eq_right hx
      exact ((congrArg Units.val e).trans Units.val_one).symm
  have htr : ∀ᶠ x : ℝ in 𝓝 0, ∀ y, t x y ∈ G.carrier := by
    rw [ht]
    exact hr.mono fun x hx ↦ cutRot_mem hx.2.2
  have hrr : ∀ᶠ x : ℝ in 𝓝 0, ∀ y, r x y ∈ G.carrier := by
    rw [hrdef]
    filter_upwards [hκr', hg.real] with x h₁ h₂
    intro y
    change cutRot S.gaugeSites (fun y ↦ S.argGauge x y * g x y) y ∈ G.carrier
    by_cases hy : y ∈ S.gaugeSites
    · rw [cutRot_of_mem hy]
      exact mul_mem (h₁ y hy) (h₂.1 y)
    · rw [cutRot, ite_eq_right hy]
      exact one_mem _
  have htG (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ x, t z x ∈ G.complexified ∧ r z x ∈ G.complexified :=
    eventually_all.2 fun x ↦ (eventually_mem_complexified_of_real (fun y hy ↦ hta y hy x) (htr.mono fun _ h ↦ h x) y hy).and (eventually_mem_complexified_of_real (fun y hy ↦ hra y hy x) (hrr.mono fun _ h ↦ h x) y hy)
  -- the members
  obtain ⟨R, hR⟩ : ∃ R : (Fin 3 → (C.pi (n + 1) S.ℓ.ord_le).Idx → ℂ) → ℂ → Config N C.size, R = fun s z ↦ ((S.v z).pieceThird S.D (pieceParameterLine s z)).gauge (t z) := ⟨_, rfl⟩
  have hRe (q : (Fin 3 → (C.pi (n + 1) S.ℓ.ord_le).Idx → ℂ) × ℂ) (μ : Fin 4) (x : Site C.size) : (R q.1 q.2 μ x : Matrix (Fin N) (Fin N) ℂ) =
      (t q.2 x : Matrix (Fin N) (Fin N) ℂ) * ((S.v (line q).2).pieceThird S.D (line q).1 μ x : Matrix (Fin N) (Fin N) ℂ) * ((t q.2 (x + unit _ μ))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
    rw [hR, hline]
    rfl
  have hls (y : ℝ) : line (S.s, (y : ℂ) * Complex.I) = (pieceParameterLine S.s (y * Complex.I), y * Complex.I) := by rw [hline]
  have hca (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∀ᶠ q in 𝓝 (S.s, (y : ℂ) * Complex.I), ∀ μ x, AnalyticAt ℂ (fun q ↦ ((S.v q.2).pieceThird S.D q.1 μ x : Matrix (Fin N) (Fin N) ℂ)) (line q) ∧
      (S.v (line q).2).pieceThird S.D (line q).1 μ x ∈ G.complexified := by
    have h : ∀ᶠ q in 𝓝 (line (S.s, (y : ℂ) * Complex.I)), ∀ μ x, AnalyticAt ℂ (fun q ↦ ((S.v q.2).pieceThird S.D q.1 μ x : Matrix (Fin N) (Fin N) ℂ)) q ∧ (S.v q.2).pieceThird S.D q.1 μ x ∈ G.complexified := by
      rw [hls]
      exact eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ (hc y hy μ x).1.eventually_analyticAt.and (hc y hy μ x).2
    exact (hlc.tendsto (S.s, (y : ℂ) * Complex.I)).eventually h
  have htaG (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∀ᶠ q : (Fin 3 → (C.pi (n + 1) S.ℓ.ord_le).Idx → ℂ) × ℂ in 𝓝 (S.s, (y : ℂ) * Complex.I), ∀ x, AnalyticAt ℂ (fun z ↦ (t z x : Matrix (Fin N) (Fin N) ℂ)) q.2 ∧ t q.2 x ∈ G.complexified :=
    (continuous_snd.tendsto (S.s, (y : ℂ) * Complex.I)).eventually ((eventually_all.2 fun x ↦ (hta y hy x).eventually_analyticAt).and (htG y hy)) |>.mono fun q hq x ↦ ⟨hq.1 x, (hq.2 x).1⟩
  have hreadq := StepFrame.exists_open_readsOldTerms (Φ := S.Φ) (n := n + 1) S.hΦ S.hnum S.hΦ.le_L (t := S.t.1) S.hn (Y₁ := S.A.readSites) (Ω := Ω) hΩ (Y := Y) hY (U := U) hU hUl (hUn.transfer hUτ) (W := W) (F := F) (σ := 1 / 2) (by norm_num) (by norm_num) hβ₀ hρ₀
    (fun y hy ↦ (ha y hy).2.1) (hr.mono fun _ h ↦ h.2.1) (fun y hy ↦ (hW y hy).2.1) (fun y hy ↦ (hW y hy).2.2.1) (e₀ := S.s) (R := R) (fun y hy b hb ↦ ?hRW) (fun y hy μ x ↦ ?hRc) (fun y hy ↦ ?hRa) ?hRr (fun y hy ↦ ?hRb)
  case hRW =>
    have h₁ := (mem_bondsIn.1 hb)
    rw [(hW y hy).1 b hb, hR, ht]
    change _ = cutRot _ _ _ * _ * (cutRot _ _ _)⁻¹
    rw [cutRot_of_mem h₁.1, cutRot_of_mem h₁.2]
    rfl
  case hRc =>
    simp only [hRe]
    have h₁ := (hta y hy x).continuousAt.comp_of_eq (f := fun q : (Fin 3 → (C.pi (n + 1) S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ q.2) (x := (S.s, (y : ℂ) * Complex.I)) continuous_snd.continuousAt rfl
    have h₂ := (hta y hy (x + unit _ μ)).val_units_inv.continuousAt.comp_of_eq (f := fun q : (Fin 3 → (C.pi (n + 1) S.ℓ.ord_le).Idx → ℂ) × ℂ ↦ q.2) (x := (S.s, (y : ℂ) * Complex.I)) continuous_snd.continuousAt rfl
    have h₃ := (hc y hy μ x).1.continuousAt.comp_of_eq (f := line) (x := (S.s, (y : ℂ) * Complex.I)) hlc.continuousAt (hls y)
    exact (h₁.mul h₃).mul h₂
  case hRa =>
    filter_upwards [hca y hy, htaG y hy] with q h₁ h₂ μ x
    refine ⟨?_, ?_⟩
    · have h₃ : AnalyticAt ℂ (fun z ↦ ((S.v (line (q.1, z)).2).pieceThird S.D (line (q.1, z)).1 μ x : Matrix (Fin N) (Fin N) ℂ)) q.2 := (h₁ μ x).1.comp_of_eq (hla q.1 q.2) rfl
      exact (((h₂ x).1.mul h₃).mul (h₂ (x + unit _ μ)).1.val_units_inv).congr (Eventually.of_forall fun z ↦ (hRe (q.1, z) μ x).symm)
    · have h₃ := (h₁ μ x).2
      rw [hline] at h₃
      rw [hR]
      exact mul_mem (mul_mem (h₂ x).2 h₃) (inv_mem (h₂ _).2)
  case hRr =>
    filter_upwards [hcr, (continuous_snd.tendsto (S.s, (0 : ℝ))).eventually htr] with q h₁ h₂ μ x
    rw [hR]
    exact mul_mem (mul_mem (h₂ x) (h₁ μ x)) (inv_mem (h₂ _))
  case hRb =>
    filter_upwards [(hW y hy).2.2.2.2] with q hq
    rw [hR]
    exact hq (t q.2) fun x hx ↦ by rw [ht]; exact cutRot_of_mem hx
  -- the boundary fields near the segment
  have hhan (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∀ᶠ q in 𝓝 (S.s, (y : ℂ) * Complex.I), ∀ i ∈ Finset.range (n + 2), ∀ μ x, AnalyticAt ℂ (fun q ↦ h q i μ x) (line q) := by
    have h' : ∀ᶠ q in 𝓝 (line (S.s, (y : ℂ) * Complex.I)), ∀ i ∈ Finset.range (n + 2), ∀ μ x, AnalyticAt ℂ (fun q ↦ h q i μ x) q := by
      rw [hls]
      exact (Finset.eventually_all _).2 fun i _ ↦ eventually_all.2 fun μ ↦ eventually_all.2 fun x ↦ (hha y hy i μ x).eventually_analyticAt
    exact (hlc.tendsto (S.s, (y : ℂ) * Complex.I)).eventually h'
  have hhall {q : (Fin 3 → (C.pi (n + 1) S.ℓ.ord_le).Idx → ℂ) × ℂ} (hq : ∀ i ∈ Finset.range (n + 2), ∀ μ x, AnalyticAt ℂ (fun q ↦ h q i μ x) q) (i : ℕ) (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun q ↦ h q i μ x) q := by
    by_cases hi : i ∈ Finset.range (n + 2)
    · exact hq i hi μ x
    · simp only [fun q ↦ hh₀ i (by rw [Finset.mem_range] at hi; omega) q μ x]
      exact analyticAt_const
  have hrot' := hrot
  rw [← ht, ← hrdef] at hrot'
  -- everything near the segment, for all parameters near `s`
  have hall := eventually_segment (e₀ := S.s) fun y hy ↦ (hreadq y hy).and ((hca y hy).and ((htaG y hy).and ((hhan y hy).and (hrot' y hy))))
  have hI₁ : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hI (s : Fin 3 → (C.pi (n + 1) S.ℓ.ord_le).Idx → ℂ) : pieceParameterLine s Complex.I = s := pieceParameterLine_I s
  have hlI (s : Fin 3 → (C.pi (n + 1) S.ℓ.ord_le).Idx → ℂ) : line (s, Complex.I) = (s, Complex.I) := by rw [hline]; exact congrArg (·, Complex.I) (hI s)
  have hone : ((1 : ℝ) : ℂ) * Complex.I = Complex.I := by rw [Complex.ofReal_one, one_mul]
  have hRI (s : Fin 3 → (C.pi (n + 1) S.ℓ.ord_le).Idx → ℂ) : R s Complex.I = ((S.v Complex.I).pieceThird S.D s).gauge (t Complex.I) := by rw [hR]; exact congrArg (fun p ↦ ((S.v Complex.I).pieceThird S.D p).gauge (t Complex.I)) (hI s)
  refine ⟨t Complex.I, fun s ↦ h (s, Complex.I), ?_, ?_⟩
  · filter_upwards [hall, hcr.curry_nhds, hhr.curry_nhds] with s h₁ h₂ h₃
    refine ⟨?_, fun b hb hbr F p hF hFG ↦ ?_⟩
    · have h₄ := (h₁ 1 hI₁).self_of_nhds.1.1
      rw [hone] at h₄
      rw [← hRI]
      exact h₄
    · rw [← hrdef]
      refine StepFrame.isPieceFamily_of_reads (Φ := S.Φ) (n := n) S.hΦ S.hnum (t := S.t.1) (hn := S.hn) hfresh'.θmv_nonneg hR24 hRM (Dc := S.Dc) S.ht.isTerm S.ht.defined hfresh'.last hfresh'.relic_le hfresh'.deep (A := S.A) (b := b) (v := S.v) hb hF hFG p
        (D := S.D) (s := s) (fun y hy μ x ↦ ?_) (fun y hy ↦ ?_) h₂ (w := t) (r₀ := r) (h := fun z ↦ h (line (s, z))) (h₀ := fun x : ℝ ↦ S.readField (Wp x) (η x) x) (fun y hy x ↦ ⟨hta y hy x, hra y hy x⟩) (fun y hy ↦ htG y hy) (htr.and hrr |>.mono fun _ h y ↦ ⟨h.1 y, h.2 y⟩)
        (fun y hy i μ x ↦ ?_) (fun i hi z μ x ↦ hh₀ i hi _ μ x) ?_ (fun y hy ↦ ?_) (U := U) (S := interior {z | (S.Φ.ReadsOldTerms S.t.1 S.hn S.A.readSites (R s z) ∧ ∀ {j : ℕ}, j ≤ n + 1 → ∀ {X : Finset (Site C.size)}, X ⊆ S.A.readSites →
          ∃ P : PairData S.Φ.D₀.toSeqDom N, S.Φ.ReadsPairData S.t.1.label (StepFrame.readSize (n + 1) j) ∅ j X (R s z) P ∧ P.U = U)}) isOpen_interior (fun y hy ↦ mem_interior_iff_mem_nhds.2 ((h₁ y hy).mono fun _ h ↦ h.1)) (fun z hz ↦ ?_) (hI s) ?_ ?_ ?_
      · exact ((h₁ y hy).self_of_nhds.2.1 μ x).1.comp_of_eq (hla s _) rfl |>.congr (Eventually.of_forall fun z ↦ by rw [hline]; rfl)
      · exact (h₁ y hy).mono fun z hz μ x ↦ by have h := (hz.2.1 μ x).2; rw [hline] at h; exact h
      · exact (hhall (h₁ y hy).self_of_nhds.2.2.2.1 i μ x).comp_of_eq (hla s _) rfl
      · rw [hline]
        rw [ht]
        exact h₃
      · exact (h₁ y hy).mono fun z hz ↦ by rw [hline]; exact hz.2.2.2.2
      · have h₅ := interior_subset hz
        rw [hR] at h₅
        exact h₅
      · rw [hbr]
      · rw [hbr, hrdef]
      · rw [hbr, hlI]
  · obtain ⟨O, hO, hOo, hsO⟩ := _root_.mem_nhds_iff.1 (hall)
    refine ⟨O, hOo, hsO, fun F p hF hFG ↦ ?_⟩
    have hk (s : Fin 3 → (C.pi (n + 1) S.ℓ.ord_le).Idx → ℂ) (hs : s ∈ O) := (hO hs 1 hI₁).self_of_nhds
    simp only [hone] at hk
    rw [← hrdef]
    refine StepFrame.readsAlong_of_reads (Φ := S.Φ) (n := n) S.hΦ S.hnum (t := S.t.1) (hn := S.hn) hfresh'.θmv_nonneg hR24 hRM (Dc := S.Dc) S.ht.isTerm S.ht.defined hfresh'.last hfresh'.relic_le hfresh'.deep (Y₁ := S.A.readSites) (S := O)
      (U := fun s ↦ ((S.v Complex.I).pieceThird S.D s).gauge (t Complex.I)) (r := fun _ ↦ t Complex.I * r Complex.I) (h := fun s ↦ h (s, Complex.I)) (fun μ x s hs ↦ ?_) (fun s hs μ x ↦ ?_) (fun x s hs ↦ analyticAt_const) (fun s hs x ↦ ?_) (fun i μ x s hs ↦ ?_)
      (fun s hs ↦ ?_) (U₀ := U) (fun s hs ↦ ?_) (fun s hs ↦ ?_) hF hFG p
    · have h₁ := ((hk s hs).2.1 μ x).1
      rw [hlI] at h₁
      have h₂ : AnalyticAt ℂ (fun s : Fin 3 → (C.pi (n + 1) S.ℓ.ord_le).Idx → ℂ ↦ ((S.v Complex.I).pieceThird S.D s μ x : Matrix (Fin N) (Fin N) ℂ)) s := h₁.comp_of_eq (f := fun s ↦ (s, Complex.I)) (analyticAt_id.prod analyticAt_const) rfl
      exact (analyticAt_const.mul h₂).mul analyticAt_const
    · have h₁ := ((hk s hs).2.1 μ x).2
      rw [hlI] at h₁
      exact mul_mem (mul_mem ((hk s hs).2.2.1 x).2 h₁) (inv_mem ((hk s hs).2.2.1 _).2)
    · have h₁ := (htG 1 hI₁).self_of_nhds x
      rw [hone] at h₁
      exact mul_mem h₁.1 h₁.2
    · have h₁ := hhall (hk s hs).2.2.2.1 i μ x
      rw [hlI] at h₁
      exact h₁.comp_of_eq (f := fun s ↦ (s, Complex.I)) (analyticAt_id.prod analyticAt_const) rfl
    · rw [← hRI]
      exact (hk s hs).1.1
    · intro j hj X hX
      rw [← hRI]
      exact (hk s hs).1.2 (j := j) hj (X := X) hX
    · have h₁ := (hk s hs).2.2.2.2
      rw [hI] at h₁
      exact h₁

/-- **The hypotheses of the pieces for an operation** (Core, `prop:chain-membership`(iii), `prop:membership-operation`): for small couplings there is a reading of the third configurations at all stages in `𝒟` and all parameters of the
polydisc, with which every term with the reading set in `D_*` has the hypotheses of the pieces. -/
theorem forSmall_readsTermPiece [ConnectedSpace G.carrier] (B : OperationBase G) (Cρ : ℝ) : ∃ (e₁ : OperationConstants G B → ℕ) (ϑc : OperationConstants G B → ℝ), (∀ K, e₁ K = e₁ K.sizeFree) ∧ (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K T _ _ ϖ _ C n} S ↦ T.Cα₁ ≤ Cρ * T.Cα₀ → 32 * K.CJ * ϖ ≤ 1 → e₁ K ≤ K.e → (∀ D ∈ S.𝒟, S.HasFirstCentre D (ϑc K)) →
      (∀ (D : S.t.1.label.ChainDomains) (hD : D ∈ S.𝒟) (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (hs : s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)), (S.atStage D hD s hs).HasCentreComponents) → S.HasThirdField → S.Φ.IsRegularNear S.t.1 S.hn S.A.readSites S.p.U →
    ∀ (g : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (η : ℂ → ScaleForms N C.size) (Wp : ℝ → Config N C.size), S.IsArgumentRotation g η → (∀ D ∈ S.𝒟, S.IsPlain (S.v Complex.I).f (fun x ↦ (S.v x).F.pairConfig) D Wp) → S.IsFreshTerm →
    ∃ b : S.A.PieceReading, (∀ x : ℝ, b.member x = S.v x) ∧ ∀ {E₀ Ec₀ : ℕ → ℝ} {κ κc : ℝ},
      (∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (S.Dc.E j hj).IsRegular G (S.Φ.Sp.regularPairs S.Φ.c j hj) (E₀ j) κ) → (∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (S.Dc.Ec j hj).IsRegularAlong G (S.Φ.Sp.derivedOver j hj) (Ec₀ j) κc) →
      ∀ (F : ScaleForms N C.size) (p : S.t.1.Pending), (fun l ↦ Form1.cast S.Φ.D₀.size_eq_N0 (F l)) ∈ S.Φ.fluct S.t.1.formation → (∀ l μ x, F l μ x ∈ G.lie) →
        ∀ τ ∈ S.t.1.action.termIdx S.t.1.label, S.t.1.action.readSupport τ ⊆ S.A.readSites → S.Φ.ReadsTermPiece S.t.1 (S.v Complex.I) b S.Dc F p τ S.hn S.𝒟 (Real.exp K.κ₁) := by
  classical
  obtain ⟨e₁, ϑc, he₁, hϑc, hread⟩ := forSmall_reading B Cρ
  refine ⟨e₁, ϑc, he₁, hϑc, ?_⟩
  refine hread.atStages.mono ?_
  intro K T f c ϖ a C n S hst hCρ hϖ he hfc hcomp hthird hUn g η Wp hg hWp hfresh
  have key (D : S.t.1.label.ChainDomains) (hD : D ∈ S.𝒟) (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (hs : s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)) :=
    hst D hD s hs hCρ hϖ he (hfc D hD) (hcomp D hD s hs) hthird hUn g η Wp hg (hWp D hD) hfresh
  choose t h hnear O hOo hsO hO using key
  refine ⟨⟨fun x ↦ S.v x, fun D s ↦ if hs : ∃ hD : D ∈ S.𝒟, s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁) then ⟨⟨fun _ ↦ t D hs.1 s hs.2, fun _ ↦ h D hs.1 s hs.2 s⟩, S.rotation g Complex.I⟩ else ⟨⟨1, 0⟩, 1⟩⟩,
    fun _ ↦ rfl, fun {E₀ Ec₀ κ κc} hE hEc F p hF hFG τ hτ hY ↦ ?_⟩
  refine StepFrame.readsTermPiece_of_localFamilies (Φ := S.Φ) (t := S.t.1) (L := S.Dc) S.ht.isTerm hE hEc hFG (hn := S.hn) hthird.chain_real hthird.compatible (ρ₀ := fun x : ℝ ↦ S.rotation g x) (h₀ := fun x : ℝ ↦ S.readField (Wp x) (η x) x) (fun D hD s hs ↦ ?_) (fun D hD s hs ↦ ?_)
    (fun D hD s₀ hs₀ ↦ ⟨⟨fun x ↦ S.v x, fun _ s ↦ ⟨⟨fun _ ↦ t D hD s₀ hs₀, fun _ ↦ h D hD s₀ hs₀ s⟩, S.rotation g Complex.I⟩⟩, rfl, ?_, O D hD s₀ hs₀, hOo D hD s₀ hs₀, hsO D hD s₀ hs₀, hO D hD s₀ hs₀ F p hF hFG⟩) hτ hY
  · exact (hnear D hD s hs).self_of_nhds.2 _ (fun _ ↦ rfl) (dite_eq_left ⟨hD, hs⟩) F p hF hFG
  · have h₁ := (hnear D hD s hs).self_of_nhds.1
    simp only [TermPieceRead.pieceRep, dite_eq_left (show ∃ _ : D ∈ S.𝒟, s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁) from ⟨hD, hs⟩)]
    exact h₁
  · exact (hnear D hD s₀ hs₀).mono fun s h ↦ h.2 _ (fun _ ↦ rfl) rfl F p hF hFG

/-- **The pieces of an operation at an argument** (Core, `prop:chain-membership`(iii), `prop:membership-operation`): for small couplings and a family of an argument with its rotation and its boundary field, there are the points of the chain
and a reading, with which every term with the reading set in `D_*` has the hypotheses of the pieces at the argument. The gauge field of the argument satisfies the condition (E2) near the sets of these terms. -/
theorem forSmall_operation_reads [ConnectedSpace G.carrier] (B : OperationBase G) (hodd : Odd B.L) (hβ : B.βd = 1 / 2) (Cρ : ℝ) :
    ∃ (w₀ m₀ : ℕ) (ε₀ ϱ₀ : ℝ) (b₀ : OperationConstants G B → ℝ) (e₀ : OperationConstants G B → ℝ → ℕ) (Cr : OperationConstants G B → ℝ) (Cs : OperationConstants G B → ℝ → ℝ), 0 < ε₀ ∧ (∀ K, 0 < b₀ K) ∧ ∀ K : OperationConstants G B, K.AreWalkNumbers w₀ → m₀ ≤ K.eMc → K.nb.ε ≤ ε₀ → K.nb.η ≤ ε₀ * K.nb.ε → ϱ₀ ≤ K.nb.ϱ → K.cb ≤ b₀ K.boundaryFree →
    ∀ Cb : ℝ, Cr K.sizeFree ≤ Cb → e₀ K.sizeFree Cb ≤ K.e → Cs K.sourceFree Cb ≤ K.m.C₂₈ → Cs K.sourceFree Cb ≤ K.m.C₄₀ → Cs K.sourceFree Cb ≤ K.Cς → ∃ f₀ c₀ a₀ : ℝ, 1 ≤ f₀ ∧ 0 < c₀ ∧ 0 < a₀ ∧ ∀ aₛ : ℝ, 0 < aₛ → aₛ ≤ a₀ → ∀ (T : ThresholdData) (f c ϖ : ℝ), f₀ ≤ f → 0 < c → c ≤ c₀ → 0 < ϖ → 32 * K.CJ * ϖ ≤ 1 → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ → T.Cα₁ ≤ Cρ * T.Cα₀ →
      ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), S.aStar = aₛ → ∀ (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
        (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom), S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz → 𝒟.Nonempty → S.IsFreshTerm → S.Φ.IsRegularNear S.t.1 S.hn S.A.readSites p.U →
        ∀ (g : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (η : ℂ → ScaleForms N C.size) (Wp : ℝ → Config N C.size), S.IsArgumentRotation g η → (∀ D ∈ 𝒟, S.IsPlain fc (fun x ↦ (Pz x).Ub.cast S.Φ.D₀.size_eq_N0.symm) D Wp) →
        ∃ (v : ℂ → S.A.TermPiecePoint) (b : S.A.PieceReading), (∀ z, (v z).f = fc ∧ (v z).F.pairConfig = (Pz z).Ub.cast S.Φ.D₀.size_eq_N0.symm) ∧ (∀ x : ℝ, b.member x = v x) ∧ (v Complex.I).IsPieceChain 𝒟 (ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)) ∧
          ∀ {E₀ Ec₀ : ℕ → ℝ} {κ κc : ℝ}, (∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (S.Dc.E j hj).IsRegular G (S.Φ.Sp.regularPairs S.Φ.c j hj) (E₀ j) κ) →
            (∀ (j : ℕ) (hj : j ≤ C.k), 1 ≤ j → j ≤ n → (S.Dc.Ec j hj).IsRegularAlong G (S.Φ.Sp.derivedOver j hj) (Ec₀ j) κc) →
            ∀ (F : ScaleForms N C.size) (q : S.t.1.Pending), (fun l ↦ Form1.cast S.Φ.D₀.size_eq_N0 (F l)) ∈ S.Φ.fluct S.t.1.formation → (∀ l μ x, F l μ x ∈ G.lie) →
              ∀ τ ∈ S.t.1.action.termIdx S.t.1.label, S.t.1.action.readSupport τ ⊆ S.A.readSites → S.Φ.ReadsTermPiece S.t.1 (v Complex.I) b S.Dc F q τ S.hn 𝒟 (Real.exp K.κ₁) := by
  classical
  obtain ⟨e₁, ϑc, he₁, hϑc, hpiece⟩ := forSmall_readsTermPiece B Cρ
  obtain ⟨cv, hcv, hav⟩ := Label.AreSmallOld.exists_fieldAverage_eq_complexAverages (G := G) B.hr B.L
  obtain ⟨m₃, e₃', ε₃, ϱ₃, A₃, KΛ, hε₃, -, -, H₃⟩ := forSmall_linkBases B (ϑ := fun K ↦ min (ϑc K) cv) fun K ↦ lt_min (hϑc K) hcv
  obtain ⟨Cr₄, H₄⟩ := forSmall_firstBoxes B (ϑ := ϑc) hϑc
  obtain ⟨m₅, Cr₅, H₅⟩ := forSmall_boxFieldMoves B (ϑ := ϑc) hϑc
  obtain ⟨m₆, e₆, ε₆, ϱ₆, Cr₆, hε₆, H₆⟩ := forSmall_secondLinkCentre B (ϑ := ϑc) hϑc
  obtain ⟨m₇, H₇⟩ := forSmall_averages_operationBackground B
  obtain ⟨m₁, ε₁, b₀, ϑ, hε₁, hb₀, hϑ, H₁⟩ := hpiece.exists_bound
  obtain ⟨w₀, m₂, ε₂, ϱ₀, b₂, e₀, Cr, Cs, hε₂, hb₂, H₂⟩ := forSmall_operationFamily B hodd hβ hϑ Cρ
  refine ⟨w₀, max (max m₇ (max m₅ m₆)) (max m₃ (max m₁ m₂)), min ε₆ (min ε₃ (min ε₁ ε₂)), max ϱ₆ (max ϱ₃ ϱ₀), fun K ↦ min (b₀ K) (b₂ K), fun K Cb ↦ max e₆ (max e₃' (max (e₀ K Cb) (e₁ K))), fun K ↦ max (max (Cr₅ K) (Cr₆ K)) (max (Cr K) (max (Cr₄ K) 1)), Cs, lt_min hε₆ (lt_min hε₃ (lt_min hε₁ hε₂)), fun K ↦ lt_min (hb₀ K) (hb₂ K), fun K hw hm₇ hε₅ hη₅ hϱ₅ hb Cb hCb₅ hee₅ hC₂₈ hC₄₀ hCς ↦ ?_⟩
  have hm₅ : max (max m₅ m₆) (max m₃ (max m₁ m₂)) ≤ K.eMc := (max_le_max (le_max_right m₇ (max m₅ m₆)) le_rfl).trans hm₇
  have hm' : max m₃ (max m₁ m₂) ≤ K.eMc := (le_max_right _ _).trans hm₅
  have hε' : K.nb.ε ≤ min ε₃ (min ε₁ ε₂) := hε₅.trans (min_le_right _ _)
  have hη' : K.nb.η ≤ min ε₃ (min ε₁ ε₂) * K.nb.ε := hη₅.trans (mul_le_mul_of_nonneg_right (min_le_right ε₆ (min ε₃ (min ε₁ ε₂))) K.hε.1.le)
  have hη₆ : K.nb.η ≤ ε₆ * K.nb.ε := hη₅.trans (mul_le_mul_of_nonneg_right (min_le_left ε₆ (min ε₃ (min ε₁ ε₂))) K.hε.1.le)
  have hϱ' : max ϱ₃ ϱ₀ ≤ K.nb.ϱ := (le_max_right _ _).trans hϱ₅
  have hCb' : max (Cr K.sizeFree) (max (Cr₄ K.sizeFree) 1) ≤ Cb := (le_max_right _ _).trans hCb₅
  have hCr₅ : Cr₅ K.sizeFree ≤ Cb := ((le_max_left _ _).trans (le_max_left _ _)).trans hCb₅
  have hCr₆ : Cr₆ K.sizeFree ≤ Cb := ((le_max_right _ _).trans (le_max_left _ _)).trans hCb₅
  have hee' : max e₃' (max (e₀ K.sizeFree Cb) (e₁ K.sizeFree)) ≤ K.e := (le_max_right _ _).trans hee₅
  have hm : max m₁ m₂ ≤ K.eMc := (le_max_right _ _).trans hm'
  have hε : K.nb.ε ≤ min ε₁ ε₂ := hε'.trans (min_le_right _ _)
  have hη : K.nb.η ≤ min ε₁ ε₂ * K.nb.ε := hη'.trans (mul_le_mul_of_nonneg_right (min_le_right ε₃ (min ε₁ ε₂)) K.hε.1.le)
  have hϱ : ϱ₀ ≤ K.nb.ϱ := (le_max_right _ _).trans hϱ'
  have hCb : Cr K.sizeFree ≤ Cb := (le_max_left _ _).trans hCb'
  have hCb₄ : Cr₄ K.sizeFree ≤ Cb := ((le_max_left _ _).trans (le_max_right _ _)).trans hCb'
  have hCb₁ : 0 < Cb := one_pos.trans_le (((le_max_right _ _).trans (le_max_right _ _)).trans hCb')
  have hCb₀ : 0 ≤ Cb := hCb₁.le
  have hee : max (e₀ K.sizeFree Cb) (e₁ K.sizeFree) ≤ K.e := (le_max_right _ _).trans hee'
  have he : e₀ K.sizeFree Cb ≤ K.e := (le_max_left _ _).trans hee
  have heK : e₁ K ≤ K.e := (he₁ K).trans_le ((le_max_right _ _).trans hee)
  obtain ⟨f₁, c₁, hf₁, hc₁, G₁⟩ := H₁ K ((le_max_left _ _).trans hm) (hε.trans (min_le_left _ _)) (hb.trans (min_le_left _ _))
  obtain ⟨f₂, c₂, a₂, -, hc₂, ha₂, G₂⟩ := H₂ K hw ((le_max_right _ _).trans hm) (hε.trans (min_le_right _ _)) (hη.trans (mul_le_mul_of_nonneg_right (min_le_right ε₁ ε₂) K.hε.1.le)) hϱ (hb.trans (min_le_right _ _)) Cb hCb he hC₂₈ hC₄₀ hCς
  obtain ⟨a₇, ha₇, G₇⟩ := H₇ K (((le_max_left _ _).trans (le_max_left _ _)).trans hm₇)
  refine ⟨max f₁ f₂, min c₁ c₂, min a₇ (min (ϑ K) a₂), hf₁.trans (le_max_left _ _), lt_min hc₁ hc₂, lt_min ha₇ (lt_min (hϑ K) ha₂), fun aₛ haₛ haϑ₇ T f c ϖ hf hc hc' hϖ hϖJ h₁ h₂ h₃ h₄ ↦ ?_⟩
  have hf₀ : 1 ≤ f := hf₁.trans ((le_max_left _ _).trans hf)
  have haϑ : aₛ ≤ min (ϑ K) a₂ := haϑ₇.trans (min_le_right _ _)
  refine ((G₇ aₛ haₛ (haϑ₇.trans (min_le_left _ _)) T f c ϖ hf₀ hc hϖ h₁ h₂ h₃).and ((H₅ K (((le_max_left _ _).trans (le_max_left _ _)).trans hm₅) Cb hCb₁ hCr₅ T f c ϖ hf₀ hc hϖ h₁ h₂ h₃).and ((H₆ K (((le_max_right _ _).trans (le_max_left _ _)).trans hm₅) ((le_max_left _ _).trans hee₅) (hε₅.trans (min_le_left _ _)) hη₆ ((le_max_left _ _).trans hϱ₅) Cb hCb₁ hCr₆ T f c ϖ hf₀ hc hϖ h₁ h₂ h₃).and ((H₄ K Cb hCb₁ hCb₄ T f c ϖ (hf₁.trans ((le_max_left _ _).trans hf)) hc hϖ h₁ h₂ h₃).and ((H₃ K ((le_max_left _ _).trans hm') ((le_max_left _ _).trans hee') (hε'.trans (min_le_left _ _)) (hη'.trans (mul_le_mul_of_nonneg_right (min_le_left ε₃ (min ε₁ ε₂)) K.hε.1.le)) ((le_max_left _ _).trans hϱ') Cb hCb₀ T f c ϖ (hf₁.trans ((le_max_left _ _).trans hf)) hϖ h₁ h₂ h₃).and ((G₁ T f c ϖ ((le_max_left _ _).trans hf) hc (hc'.trans (min_le_left _ _)) hϖ h₁ h₂ h₃).and (G₂ aₛ haₛ (haϑ.trans (min_le_right _ _)) T f c ϖ ((le_max_right _ _).trans hf) hc (hc'.trans (min_le_right _ _)) hϖ h₁ h₂ h₃ h₄))))))).mono ?_
  rintro a C ⟨I₇, I₅, I₆, I₄, I₃, I₁, I₂⟩ n S haS 𝒟 Yp fc p Pz Fz hP ⟨D, hD⟩ hfresh hUn g η Wp hg hWp
  obtain ⟨v, t₀, t₁, τ₀, e₃, ς, ⟨ht, ht₁, ht₀⟩, hτ₀, he₃, hς, hvf, hv, hthird, hcc⟩ := I₂ n S haS 𝒟 Yp fc p Pz Fz hP
  have hU (z : ℂ) : (v z).F.pairConfig = (Pz z).Ub.cast S.Φ.D₀.size_eq_N0.symm := by
    rw [(hv.pair z).1, Config.cast_cast, Config.cast_rfl]
  have hpU : p.U = (S.A.centre.chainOf S.ξ.treated (v Complex.I).f).base.toConfig.cast S.Φ.D₀.size_eq_N0 := by rw [hvf]; exact hP.gauge
  have hpoff : ∀ z, ∀ b ∉ bondsIn ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated)),
      (v z).F.pairConfig b.1 b.2 = (S.A.centre.chainOf S.ξ.treated (v Complex.I).f).base.toConfig b.1 b.2 := fun z b hb ↦ by
    have h := hP.off z b hb
    rw [(hv.pair z).1, Config.cast_apply_cast] at h
    rw [h, hvf]
  have hcentre : ∀ D ∈ 𝒟, S.A.IsRealCentre K.nb.Kd K.nb.ε D (S.A.centre.chainOf S.ξ.treated (v Complex.I).f) ∧
      ∀ X (hX : X ∈ S.ξ.treated), X ⊆ D.Y₂ → ∃ x V w, S.IsComponentPoint hX x V w ((v Complex.I).f X) := by
    rw [hvf]
    refine fun D hD ↦ ⟨hP.centre D hD, fun X hX hXY ↦ ?_⟩
    obtain ⟨x, V, w, h, -⟩ : ∃ x V w, S.IsComponentPoint hX x V w (fc X) ∧ EqOnBondsIn ((C.pi n S.t.1.label.ord_le).unionSites X) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig := hP.component D hD X hX hXY
    exact ⟨x, V, w, h⟩
  obtain ⟨R, hR⟩ : ∃ R : OperationFamily G K T f c ϖ a C n, R = OperationFamily.mk (toOperationSetting := S) 𝒟 Yp hP.stage p Pz Fz v t₀ t₁ τ₀ e₃ ς ht ht₁ he₃ hς hv hP.order hP.domains hP.set hpoff hpU hcentre D hD 0 (mem_ball_self (Real.exp_pos _)) := ⟨_, rfl⟩
  have hread := I₁ n R (by rw [hR]; exact ht₀) (by rw [hR]; exact hτ₀) (by rw [hR]; exact haS.trans_le (haϑ.trans (min_le_left _ _)))
  subst hR
  obtain ⟨hϑ₃, -, hbase⟩ := I₃ n S 𝒟 Yp fc p Pz Fz hP
  have hfc : ∀ D' ∈ 𝒟, ∃ (Zr : MinimiserCentre G C.toScales) (t : ℝ), t ≤ ϑc K ∧ S.A.h𝒳.IsFirstCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D'.Y₃ S.A.centre.box Zr (S.A.centre.chainOf S.ξ.treated (v Complex.I).f) t ∧
      (∃ (Y₀ : Finset (C.pi n S.t.1.label.ord_le).Idx → GField G (C.cellNum n)) (h₀ : Finset (C.pi n S.t.1.label.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)), ∀ X ∈ S.ξ.treated, X ⊆ D'.Y₃ →
        (∀ y ∉ (C.cells n S.t.1.label.ord_le).pointsIn (S.t.1.label.treatedBox (S.op n).toOperationParams X), h₀ X y = 1) ∧
        G.IsMoveOn (S.t.1.label.treatedBoxBonds (S.op n) X) (fieldAverage C.toScales B.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated (v Complex.I).f).base).toConfig (ϑc K) (Y₀ X).toConfig ∧
        ∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, (S.A.centre.chainOf S.ξ.treated (v Complex.I).f).boxField.toConfig b.1 b.2 = (h₀ X • Y₀ X).toConfig b.1 b.2) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X ∈ S.ξ.treated, X ⊆ D'.Y₃ → G.IsMoveOn (S.t.1.label.treatedBoxBonds (S.op n) X) (S.A.centre.chainOf S.ξ.treated (v Complex.I).f).boxField.toConfig (ϑc K)
        (S.t.1.label.boxPairBackgroundAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (v (y * Complex.I)).F.pairConfig n))) ∧
      ∃ h₂ : Site C.size → G.carrier,
        (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D'.Y₂)).IsLinkCentre S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG K.ν (ϑc K)
          (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D'.Y₂)).X (S.A.centre.chainOf S.ξ.treated (v Complex.I).f).base)
          (fun x ↦ (h₂ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL (S.A.centre.chainOf S.ξ.treated (v Complex.I).f)) ∧
        ∀ x ∈ (C.pi n S.t.1.label.ord_le).unionSites D'.Y₂ \ S.t.1.label.treatedBoxRegion (S.op n).toOperationParams S.ξ.treated,
          (S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D'.Y₂)).cellGauge (fun x ↦ (h₂ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) x = 1 := fun D' hD' ↦ by
    obtain ⟨Zr, Zr₂, -, hZr, -⟩ := hbase D' hD'
    obtain ⟨hY₃p, Y₀, h₀, hbox⟩ := I₄ n S 𝒟 Yp fc p Pz Fz hP
    rw [hvf]
    refine ⟨Zr, B.CR * (Cb * S.Φ.ρ.ρ₁ n), hϑ₃.trans (min_le_left _ _), hZr, ⟨Y₀, h₀, fun X hX hXY ↦ hbox X hX (hXY.trans (hY₃p D' hD'))⟩, fun y hy X hX hXY ↦ ?_, I₆ n S 𝒟 Yp fc p Pz Fz hP D' hD'⟩
    rw [hU]
    exact I₅ n S 𝒟 Yp fc p Pz Fz hP y hy X hX (hXY.trans (hY₃p D' hD'))
  -- the components at the gauge field of the centre
  have hcut : ∀ D' ∈ 𝒟, ∀ X ∈ S.ξ.treated, X ⊆ D'.Y₂ → ∀ b ∈ S.t.1.label.treatedBoxBonds (S.op n) X, (S.A.centre.chainOf S.ξ.treated fc).cutReference.toComplex n b.1 b.2 =
      S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.A.centre.chainOf S.ξ.treated fc).base.toConfig n) n b.1 b.2 := fun D' hD' X hX hXY b hb ↦ by
    obtain ⟨Zr, Zr₂, -, hZr, hZr₂, -⟩ := hbase D' hD'
    have hY₂₃ : D'.Y₂ ⊆ D'.Y₃ := CubeGrid.unionSites_subset_unionSites.1 (((C.pi n S.t.1.label.ord_le).subset_enlargeSites 1 _).trans (hv.geometry.outerStageDomains (D := D') (hP.stage D' hD').1).2.2.1)
    have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
      rw [S.h𝔫]
      exact S.hmin.usesMinimiserConstants B.hr B.hG
    have hr𝔫 : S.A.𝔫.cubeTest.r = B.r := by rw [huse.cubeTest_eq]; rfl
    have hreg : SupportField.restrict ((C.pi n S.t.1.label.ord_le).unionSites D'.Y₃ ∩ (S.t.1.label.linkSupport ∪ S.t.1.label.treatedRegion S.ξ.treated)) (S.A.centre.chainOf S.ξ.treated fc).base ∈
        regularFields (S.A.h𝒳.chainNewSeq S.A.hL) ((C.pi n S.t.1.label.ord_le).unionSites D'.Y₃ ∩ (S.t.1.label.linkSupport ∪ S.t.1.label.treatedRegion S.ξ.treated)) S.A.𝔫.cubeTest.hG (B.CR * (Cb * S.Φ.ρ.ρ₁ n)) :=
      restrict_mem_regularFields_of_subset (LocalisedSetting.Y_subset_X (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D'.Y₃))) hZr.isReferenceField.mem_regularFields
    have hM : ∀ {r : ℝ} (hr' : G.IsLogRadius r), r = B.r → ∀ d ∈ C.bondsWithin n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X),
        (fieldAverage C.toScales hr' n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base).toConfig d.1 d.2 = C.complexAverages (S.A.centre.chainOf S.ξ.treated fc).base.toConfig n d.1 d.2 := by
      rintro r hr' rfl
      exact hav S.hCL S.A.h𝒳 S.A.hL (Y := D'.Y₃) (hG := S.A.𝔫.cubeTest.hG) (t := B.CR * (Cb * S.Φ.ρ.ρ₁ n)) (U := (S.A.centre.chainOf S.ξ.treated fc).base) hZr.nonneg (hϑ₃.trans (min_le_right _ _)) hreg X hX (hXY.trans hY₂₃)
    exact (hZr₂.cutReference_eq X hX hXY b hb).trans (CubeTestParams.boxPairReference_apply_congr ((CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi S.t.1.label.ord_le))
      (fun d hd ↦ hM S.A.𝔫.cubeTest.hr hr𝔫 d (Finset.mem_sdiff.1 hd).1) ((S.A.h𝒳 X hX).bondsMeeting_treatedBox_subset_bondsWithin S.t.1.label.ord_le le_rfl hb))
  rw [← hvf Complex.I] at hcc hcut
  obtain ⟨b, hb, hb'⟩ := hread h₄ hϖJ heK hfc (fun D' hD' _ _ ↦ ⟨fun X hX hXY ↦ (hcc D' hD' X hX (CubeGrid.unionSites_subset_unionSites.1 hXY)).1, fun X hX hXY ↦ hcut D' hD' X hX (CubeGrid.unionSites_subset_unionSites.1 hXY),
    fun X hX hXY ↦ (hcc D' hD' X hX (CubeGrid.unionSites_subset_unionSites.1 hXY)).2, fun x V h X hX b hb ↦ I₇ n S haS x V h X hX b hb⟩) hthird hUn g η Wp hg (fun D hD ↦ by
    have h := hWp D hD
    simp only [← hU] at h
    change S.IsPlain (v Complex.I).f _ D Wp
    rw [hvf]
    exact h) hfresh
  have hchain := hthird.chain 1 ⟨by norm_num, le_rfl⟩
  rw [Complex.ofReal_one, one_mul] at hchain
  exact ⟨v, b, fun z ↦ ⟨hvf z, hU z⟩, hb, hchain, fun {_ _ _ _} hE hEc F q hF hFG τ hτ hY ↦ hb' hE hEc F q hF hFG τ hτ hY⟩

end CoreLean.WilsonLoop

end
