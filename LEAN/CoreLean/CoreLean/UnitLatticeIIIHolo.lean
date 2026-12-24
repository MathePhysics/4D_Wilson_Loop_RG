module

public import CoreLean.UnitLatticeIIIProof

@[expose] public section

/-! # The proof of `thm:unit-lattice`(iii): the holomorphy of the form at the pairs (S3)

BALABAN_CORE.tex, l. 7925: "the operators `G₁`, `(QG₁Q^*)^{-1}`, and `H₁` are holomorphic in `(A', 𝐉)` … The average
`V^{(n)} = Mⁿ(e^{ia₀A'}U_{n+1})` is, near `𝒪`, of the form `e^{iX}V^{(n)}_0` … holomorphic in `A'` … so `C`, `h`, `Q̃`,
`C̃^{(2)}`, and `𝐆^{(2)}` are holomorphic in `A'`". The Landau side is `pair_landau_kernels`. This module gives the
unit side and the entries:
* operators on a finite-dimensional space are analytic when their values are (`clm_analyticAt_of_apply`);
* the bounds of `PairDomain` are open (`eventually_pairBnd`), so that near a pair the decomposition
  `V(q) = e^{iX(q)}Mⁿ(U)` holds for `U(N)` on the bonds whose end blocks lie in `Ω_n` (`pair_UN_decomp`);
* `Qt`, `Ct`, `qc`, `C̃^{(2)}` read `V` on the bonds of `B¹(c)` only, `B̃` on those of `B(y)` (`Qt_congr`, …). -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge AxialReference

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Operators from their values -/

/-- **An operator family on a finite-dimensional space is analytic when its values are**: in a basis `(b_i)`,
`T(p) = Σ_i b_i^* ⊗ T(p)b_i`. -/
lemma clm_analyticAt_of_apply {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {T : E → V →L[ℂ] W} {p₀ : E} (hT : ∀ v, AnalyticAt ℂ (fun p => T p v) p₀) : AnalyticAt ℂ T p₀ := by
  let b := Module.finBasis ℂ V
  have e : ∀ p, T p = ∑ i, ContinuousLinearMap.smulRightL ℂ V W
      (LinearMap.toContinuousLinearMap (b.coord i)) (T p (b i)) := by
    intro p
    ext w
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply]
    have hi : ∀ i, (ContinuousLinearMap.smulRightL ℂ V W (LinearMap.toContinuousLinearMap (b.coord i))
        (T p (b i))) w = b.repr w i • T p (b i) := fun i => rfl
    simp only [hi]
    conv_lhs => rw [← b.sum_repr w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
  have e' : T = fun p => ∑ i, ContinuousLinearMap.smulRightL ℂ V W
      (LinearMap.toContinuousLinearMap (b.coord i)) (T p (b i)) := funext e
  rw [e']
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℂ V W (LinearMap.toContinuousLinearMap (b.coord i))).analyticAt _ |>.comp_of_eq
      (hT (b i)) rfl

/-! ### The bounds of `PairDomain` are open -/

/-- The value of the first form of a pair at a bond is linear (hence analytic) in the pair. -/
lemma analyticAt_fst_apply {m : ℕ} [NeZero m] (μ : Fin 4) (x : Site m) (p : Form1 N m × Form1 N m) :
    AnalyticAt ℂ (fun q : Form1 N m × Form1 N m => q.1 μ x) p :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site m => Mat) x).comp
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site m → Mat) μ).comp
      (ContinuousLinearMap.fst ℂ (Form1 N m) (Form1 N m)))).analyticAt p

/-- The value of the second form of a pair at a bond is linear (hence analytic) in the pair. -/
lemma analyticAt_snd_apply {m : ℕ} [NeZero m] (μ : Fin 4) (x : Site m) (p : Form1 N m × Form1 N m) :
    AnalyticAt ℂ (fun q : Form1 N m × Form1 N m => q.2 μ x) p :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site m => Mat) x).comp
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site m → Mat) μ).comp
      (ContinuousLinearMap.snd ℂ (Form1 N m) (Form1 N m)))).analyticAt p

/-- The norm of a covariant difference of the first form of a pair is continuous in the pair. -/
lemma continuousAt_covdiff {m : ℕ} [NeZero m] (W : GLN) (c : ℂ) (μ : Fin 4) (y x : Site m)
    (p : Form1 N m × Form1 N m) :
    ContinuousAt (fun q : Form1 N m × Form1 N m => ‖c • (Ad W (q.1 μ y) - q.1 μ x)‖) p := by
  let π : Site m → Form1 N m × Form1 N m →L[ℂ] Mat := fun z =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site m => Mat) z).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site m → Mat) μ).comp
        (ContinuousLinearMap.fst ℂ (Form1 N m) (Form1 N m)))
  let L : Form1 N m × Form1 N m →L[ℂ] Mat := c • ((RelativeAverage.AdL W).comp (π y) - π x)
  have hL : ∀ q, ‖L q‖ = ‖c • (Ad W (q.1 μ y) - q.1 μ x)‖ := fun q => rfl
  exact ((L.analyticAt p).continuousAt.norm).congr (Filter.Eventually.of_forall hL)

/-- **The bounds of `PairDomain` hold near a pair at which they hold**: finitely many strict inequalities between
continuous functions of the pair (`ContinuousAt.eventually_lt`). -/
lemma eventually_pairBnd [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom}
    {U : Config N (SequenceAverages.N0 S)} {a : ℝ}
    {p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} (hp : PairBnd hG S U a p) :
    ∀ᶠ q in 𝓝 p, PairBnd hG S U a q := by
  unfold PairBnd at hp ⊢
  rw [Filter.eventually_all]; intro μ
  rw [Filter.eventually_all]; intro x
  obtain ⟨h1, h2, h3⟩ := hp μ x
  have c1 : ContinuousAt (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      WalkLocal.vectorBlockSpacing S x * ‖q.1 μ x‖) p :=
    continuousAt_const.mul (analyticAt_fst_apply μ x p).continuousAt.norm
  have c2 : ContinuousAt (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      WalkLocal.vectorBlockSpacing S x ^ 3 * ‖q.2 μ x - current (PairConcrete.aC S) hG U μ x‖) p :=
    continuousAt_const.mul ((analyticAt_snd_apply μ x p).continuousAt.sub continuousAt_const).norm
  have c3 : ∀ ν, ContinuousAt (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      WalkLocal.vectorBlockSpacing S x ^ 2 *
        ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (Ad (U ν x) (q.1 μ (x + unit _ ν)) - q.1 μ x)‖) p := fun ν =>
    continuousAt_const.mul (continuousAt_covdiff (U ν x) _ μ (x + unit _ ν) x p)
  refine (ContinuousAt.eventually_lt (g := fun _ => a) c1 continuousAt_const h1).and
    ((ContinuousAt.eventually_lt (g := fun _ => a) c2 continuousAt_const h2).and ?_)
  rw [Filter.eventually_all]
  exact fun ν => ContinuousAt.eventually_lt (g := fun _ => a) (c3 ν) continuousAt_const (h3 ν)

/-! ### Locality in the configuration -/

section Locality

variable {n : ℕ} [NeZero n] {h : ℕ}

/-- `C̃^{(2)}(B, B')(c)` reads `V` on the bonds of `B¹(c)` only (`unitLog_congr`, `Ct_congr`). -/
lemma Ct2bil_congr (hn : 4 * h + 2 ≤ n) {y : Site n} {μ : Fin 4} {V V' : Config N n}
    (hVV : ∀ ν z, BondBc y h μ ν z → V ν z = V' ν z) (B B' : Form1 N n) :
    Ct2bil V B B' y μ h = Ct2bil V' B B' y μ h := by
  have hf : (fun B'' => Ct V B'' y μ h) = fun B'' => Ct V' B'' y μ h :=
    funext (Ct_congr fun B => unitLog_congr hn hVV (fun _ _ _ => rfl))
  unfold Ct2bil
  rw [hf]

/-- `B̃(y, x)` reads `V` on the bonds of the block `B(y)` only (`trans_local`). -/
lemma Btil_congr_cfg (hn : 4 * h + 2 ≤ n) {y : Site n} {V V' : Config N n}
    (hVV : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → V μ z = V' μ z) (x : BlockPaths.Pts h) :
    Btil V y h x = Btil V' y h x := by
  have hf : (fun B : Form1 N n => (1 / Complex.I : ℂ) • LogM ((RelativeAverage.trans (AverageHolo.moveC V B) y h x *
      (RelativeAverage.trans V y h x)⁻¹ : GLN) : Mat)) =
      fun B => (1 / Complex.I : ℂ) • LogM ((RelativeAverage.trans (AverageHolo.moveC V' B) y h x *
        (RelativeAverage.trans V' y h x)⁻¹ : GLN) : Mat) := by
    funext B
    rw [RelativeAverage.trans_local hn (V := AverageHolo.moveC V B) (V' := AverageHolo.moveC V' B)
      (fun μ z h1 h2 => by simp only [AverageHolo.moveC, hVV μ z h1 h2]) x, RelativeAverage.trans_local hn hVV x]
  unfold Btil
  rw [hf]

/-- **The bond hypothesis depends on the configuration and the exponent on the bonds of `B¹(c)` only.** -/
lemma bondHyp_congr {G : GaugeGroup N} {rM : ℝ} {y : Site n} {μ : Fin 4} {V V' : Config N n} {u : Site n → GLN}
    {A A' : Form1 N n} (H : BondHyp G h rM y μ V u A) (hVV : ∀ ν z, BondBc y h μ ν z → V ν z = V' ν z)
    (hAA : ∀ ν z, BondBc y h μ ν z → A ν z = A' ν z) : BondHyp G h rM y μ V' u A' := by
  classical
  have hr : restrictC y h μ A = restrictC y h μ A' := by
    funext ν z
    by_cases hz : BondBc y h μ ν z
    · rw [restrictC_of_bond hz, restrictC_of_bond hz, hAA ν z hz]
    · rw [restrictC_of_not_bond hz, restrictC_of_not_bond hz]
  refine ⟨H.hn, H.u_G, H.u0, fun ν z hz => hAA ν z hz ▸ H.A_lieC ν z hz, ?_, fun ν z hz => ?_⟩
  · have e : normC y h μ A' = normC y h μ A := by simp only [normC, hr]
    rw [e]; exact H.A_small
  · rw [← hAA ν z hz]
    have := H.gauge ν z hz
    show u z * V' ν z * (u (z + unit n ν))⁻¹ = _
    rw [← hVV ν z hz]
    exact this

end Locality

/-! ### The decomposition near a pair -/

/-- **The decomposition of `V(q) = Mⁿ(e^{ia₀q.1}U)` for `U(N)` at a pair with the bounds of `PairDomain`**: on the
bonds whose end blocks lie in `Ω_n`, `V(q) = e^{iX(q)}Mⁿ(U)` with `‖X(q)‖ ≤ 2Ca`, and `X` is holomorphic in the
fluctuation there (`ulf_decomp`, `ulf_analytic` for `U(N)`, whose `𝔤^c` is `M_N(ℂ)`, with `plaqWith_of_regular`). -/
theorem pair_UN_decomp [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ}, n < S.k →
      ∀ {U : Config N (SequenceAverages.N0 S)} {α₀ : ℝ}, RetainedGauge.RegularField S hG U α₀ → 0 ≤ α₀ →
      ∀ {a : ℝ} {q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)},
      PairBnd hG (oldSeq S n) U a q → α₀ / 10 + 2 * a < c →
      ∀ ν z, blockN S n z ⊆ S.ef ⁻¹' S.Ω n → blockN S n (z + unit _ ν) ⊆ S.ef ⁻¹' S.Ω n →
        Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n ν z =
          expU (Complex.I • ulfX S n U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1) ν z) *
            Vq (hS S) S.mT S.k U n ν z ∧
        ‖ulfX S n U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1) ν z‖ ≤ C * (2 * a) ∧
        AnalyticAt ℂ (fun B => ulfX S n U B ν z) (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1) := by
  obtain ⟨c₁, C, hc₁, hC, hDec⟩ := ulf_decomp (unitaryGauge (N := N)) unitaryGauge_isClosed hN h hh
  obtain ⟨c₂, hc₂, hAn⟩ := ulf_analytic (unitaryGauge (N := N)) unitaryGauge_isClosed hN h hh
  refine ⟨min c₁ c₂, C, lt_min hc₁ hc₂, hC, ?_⟩
  intro S hSh n hn U α₀ hU hα₀ a q hq hsmall ν z hb1 hb2
  have hU' : LatticeKappa.IsGField (unitaryGauge (N := N)) U := fun μ x => G.unitary _ (hU.1 μ x)
  have ha : 0 ≤ a := (mul_nonneg (WalkLocal.vectorBlockSpacing_pos _ 0).le (norm_nonneg _)).trans (hq 0 0).1.le
  have hPW := plaqWith_of_regular hG S hn hU hα₀ hq
  obtain ⟨hdec, hXn, -⟩ := hDec S hSh n hn.le (S.ef ⁻¹' S.Ω n) U hU'
    (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1) (α₀ / 10) (2 * a) (by positivity) (by positivity)
    (hsmall.trans_le (min_le_left _ _)) hPW ν z hb1 hb2
  exact ⟨hdec, hXn, hAn S hSh n hn.le _ U hU' _ (α₀ / 10) (2 * a) (by positivity) (by positivity)
    (hsmall.trans_le (min_le_right _ _)) hPW ν z hb1 hb2⟩

/-- **The exponent on the bonds of `B¹(c)`**: `X(A'')` of `lem:unit-local-field` restricted to the bonds of `B¹(c)`. -/
def Xc [NeZero N] (S : SeqDom) (n : ℕ) (U : Config N (SequenceAverages.N0 S))
    (c' : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))) (A'' : Form1 N (SequenceAverages.N0 S)) :
    Form1 N (nn (hS S) S.mT S.k n) :=
  restrictC (cm (hS S) S.mT S.k n c') (hS S) c'.1 (ulfX S n U A'')

/-- **`Xc` is holomorphic** where the components of `X` on the bonds of `B¹(c)` are. -/
lemma Xc_analyticAt [NeZero N] {S : SeqDom} {n : ℕ} {U : Config N (SequenceAverages.N0 S)}
    {c' : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))} {A₀ : Form1 N (SequenceAverages.N0 S)}
    (hA : ∀ ν z, BondBc (cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z →
      AnalyticAt ℂ (fun B => ulfX S n U B ν z) A₀) :
    AnalyticAt ℂ (Xc S n U c') A₀ := by
  classical
  refine analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun z => ?_
  by_cases hz : BondBc (cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z
  · exact (hA ν z hz).congr (Filter.Eventually.of_forall fun B => (restrictC_of_bond hz _).symm)
  · have e : (fun B => Xc S n U c' B ν z) = fun _ => (0 : Mat) := funext fun B => restrictC_of_not_bond hz _
    rw [e]
    exact analyticAt_const

/-! ### The maps of the unit lattice at a moving configuration -/

/-- **`Q̃`, `(Lq_c)⁻¹`, `C̃^{(2)}` at a moving configuration are holomorphic**: if near `p` the configurations `V(q)`
agree on the bonds of `B¹(c)` with `e^{iX(q)}W` for a holomorphic `X`, and `lem:unit-maps` applies at `X(p)`
(`um_joint_analytic`: the gauge `u` brings `W` to `e^{iA}`, `‖X(p)‖ + ‖A‖ ≤ 1/10`, the bond hypothesis at
`e^{iX(p)}W`), then `q ↦ Q̃(V(q))B(q)`, `q ↦ (Lq_c(V(q)))⁻¹` (`analyticAt_inverse_comp`, the unit by `q_unit`) and
`q ↦ C̃^{(2)}(V(q))(B(q), B'(q))` (the second derivative of the jointly holomorphic `C̃`, by
`partial_fderiv_joint_analyticAt`) are holomorphic at `p`; the maps read `V` on the bonds of `B¹(c)` only. -/
theorem bond_moved_analytic [NeZero N] {G : GaugeGroup N} {n : ℕ} [NeZero n] {h : ℕ} {y : Site n} {μ : Fin 4}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {W : Config N n} {u : Site n → GLN} {A : Form1 N n}
    {X : E → Form1 N n} {V : E → Config N n} {p : E}
    (hX : AnalyticAt ℂ X p) (hu : ∀ z, InBc y h μ z → u z ∈ G.carrier) (hu0 : u y = 1) (hn : 4 * h + 2 ≤ n)
    (hV : ∀ ν z, BondBc y h μ ν z → (W.gauge u) ν z = expU (Complex.I • A ν z))
    (hs : ∀ ν z, BondBc y h μ ν z → ‖X p ν z‖ + ‖A ν z‖ ≤ 1 / 10)
    {rM : ℝ} (hrM : 0 < rM) (H : BondHyp G h rM y μ (AverageHolo.moveC W (X p)) u (psiForm y h μ u A (X p)))
    (hev : ∀ᶠ q in 𝓝 p, ∀ ν z, BondBc y h μ ν z → V q ν z = AverageHolo.moveC W (X q) ν z) :
    (∀ B : E → Form1 N n, AnalyticAt ℂ B p → AnalyticAt ℂ (fun q => Qt (V q) y μ h (B q)) p) ∧
    AnalyticAt ℂ (fun q => Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc (V q) y μ h)) p ∧
    (∀ B B' : E → Form1 N n, AnalyticAt ℂ B p → AnalyticAt ℂ B' p →
      AnalyticAt ℂ (fun q => Ct2bil (V q) (B q) (B' q) y μ h) p) := by
  obtain ⟨-, hQt, hCt, -⟩ := um_joint_analytic hrM hn hu hu0 hV hs H
  have hQop : AnalyticAt ℂ (fun X' => Qt (AverageHolo.moveC W X') y μ h) (X p) :=
    clm_analyticAt_of_apply fun B =>
      AnalyticAt.comp (g := fun p' : Form1 N n × Form1 N n => Qt (AverageHolo.moveC W p'.1) y μ h p'.2)
        (f := fun X' : Form1 N n => (X', B)) (x := X p) (hQt B) (analyticAt_id.prod analyticAt_const)
  have hcongr : ∀ᶠ q in 𝓝 p, ∀ B'', unitLog (V q) B'' y μ h = unitLog (AverageHolo.moveC W (X q)) B'' y μ h :=
    hev.mono fun q hq B'' => unitLog_congr hn hq (fun _ _ _ => rfl)
  refine ⟨fun B hB => ?_, ?_, fun B B' hB hB' => ?_⟩
  · have h1 := SFAnalytic.clm_apply_analyticAt
      (AnalyticAt.comp (g := fun X' => Qt (AverageHolo.moveC W X') y μ h) (f := X) (x := p) hQop hX) hB
    refine h1.congr (hcongr.mono fun q hq => ?_)
    show Qt (AverageHolo.moveC W (X q)) y μ h (B q) = Qt (V q) y μ h (B q)
    rw [Qt_congr hq]
  · have hqop : AnalyticAt ℂ (fun X' => ((2 * h + 1 : ℕ) : ℂ) • qc (AverageHolo.moveC W X') y μ h) (X p) := by
      have e : (fun X' => ((2 * h + 1 : ℕ) : ℂ) • qc (AverageHolo.moveC W X') y μ h) = fun X' =>
          ((ContinuousLinearMap.compL ℂ Mat (Form1 N n) Mat).flip (deltaB (bZero y μ h)))
            (((2 * h + 1 : ℕ) : ℂ) • Qt (AverageHolo.moveC W X') y μ h) := by
        funext X'
        rw [qc, ← ContinuousLinearMap.smul_comp]
        rfl
      rw [e]
      exact ((ContinuousLinearMap.analyticAt _ _).comp_of_eq (hQop.const_smul (c := ((2 * h + 1 : ℕ) : ℂ))) rfl)
    have hunit : IsUnit (((2 * h + 1 : ℕ) : ℂ) • qc (AverageHolo.moveC W (X p)) y μ h) := (q_unit H hrM).1
    obtain ⟨w, hw⟩ := hunit
    have hi := analyticAt_inverse (𝕜 := ℂ) (A := Mat →L[ℂ] Mat) w
    rw [hw] at hi
    have h2 := hi.comp_of_eq ((hqop.comp_of_eq hX rfl :
      AnalyticAt ℂ (fun q => ((2 * h + 1 : ℕ) : ℂ) • qc (AverageHolo.moveC W (X q)) y μ h) p)) rfl
    refine h2.congr (hcongr.mono fun q hq => ?_)
    show Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc (AverageHolo.moveC W (X q)) y μ h) =
      Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc (V q) y μ h)
    rw [qc_congr hq]
  · have hC0 := hCt 0 (by rw [normC_zero]; exact r0_pos hrM)
    have hD1 := WalkLocal.partial_fderiv_joint_analyticAt hC0
    have hD2 := WalkLocal.partial_fderiv_joint_analyticAt hD1
    have hD2' := hD2.comp_of_eq (analyticAt_id.prod analyticAt_const :
      AnalyticAt ℂ (fun X' : Form1 N n => (id X', (0 : Form1 N n))) (X p)) rfl
    have h3 := SFAnalytic.clm_apply_analyticAt (SFAnalytic.clm_apply_analyticAt (hD2'.comp_of_eq hX rfl) hB) hB'
    have h4 := h3.const_smul (c := (2 : ℂ)⁻¹)
    refine h4.congr (hcongr.mono fun q hq => ?_)
    have hf' : (fun B'' => Ct (V q) B'' y μ h) = fun B'' => Ct (AverageHolo.moveC W (X q)) B'' y μ h :=
      funext (Ct_congr hq)
    show (2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ (fun B'' => Ct (AverageHolo.moveC W (X q)) B'' y μ h)) 0 (B q) (B' q) =
      Ct2bil (V q) (B q) (B' q) y μ h
    unfold Ct2bil
    rw [hf']

/-- **`D̃` at a moving configuration is holomorphic** (the companion of `bond_moved_analytic`): under its hypotheses, with
the bond hypothesis at the radius `r_M`, `q ↦ D̃(V(q))(B(q))` at the radius `a₇` is holomorphic at `p` where
`‖B(p)‖_c < a₇` (`um_joint_analytic`, `Dt_congr`). -/
theorem bond_moved_analytic_Dt [NeZero N] {G : GaugeGroup N} {n : ℕ} [NeZero n] {h : ℕ} {y : Site n} {μ : Fin 4}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {W : Config N n} {u : Site n → GLN} {A : Form1 N n}
    {X : E → Form1 N n} {V : E → Config N n} {p : E}
    (hX : AnalyticAt ℂ X p) (hu : ∀ z, InBc y h μ z → u z ∈ G.carrier) (hu0 : u y = 1) (hn : 4 * h + 2 ≤ n)
    (hV : ∀ ν z, BondBc y h μ ν z → (W.gauge u) ν z = expU (Complex.I • A ν z))
    (hs : ∀ ν z, BondBc y h μ ν z → ‖X p ν z‖ + ‖A ν z‖ ≤ 1 / 10)
    {rM : ℝ} (hrM : 0 < rM) (H : BondHyp G h rM y μ (AverageHolo.moveC W (X p)) u (psiForm y h μ u A (X p)))
    (hev : ∀ᶠ q in 𝓝 p, ∀ ν z, BondBc y h μ ν z → V q ν z = AverageHolo.moveC W (X q) ν z)
    (B : E → Form1 N n) (hB : AnalyticAt ℂ B p) (hBa : normC y h μ (B p) < a7 h rM) :
    AnalyticAt ℂ (fun q => Dt (V q) y μ h (a7 h rM) (B q)) p := by
  obtain ⟨-, -, -, hDt⟩ := um_joint_analytic hrM hn hu hu0 hV hs H
  have hcongr : ∀ᶠ q in 𝓝 p, ∀ B'', unitLog (V q) B'' y μ h = unitLog (AverageHolo.moveC W (X q)) B'' y μ h :=
    hev.mono fun q hq B'' => unitLog_congr hn hq (fun _ _ _ => rfl)
  have h1 := AnalyticAt.comp_of_eq (g := fun p' : Form1 N n × Form1 N n =>
    Dt (AverageHolo.moveC W p'.1) y μ h (a7 h rM) p'.2) (f := fun q => (X q, B q)) (hDt (B p) hBa) (hX.prod hB) rfl
  refine h1.congr (hcongr.mono fun q hq => ?_)
  show Dt (AverageHolo.moveC W (X q)) y μ h (a7 h rM) (B q) = Dt (V q) y μ h (a7 h rM) (B q)
  rw [Dt_congr hq]

/-- **`Q̃`, `(Lq_c)⁻¹`, `C̃^{(2)}` at `V(q) = Mⁿ(e^{ia₀q.1}U)` are holomorphic at the pairs of (iii)**, at every
`c ∈ 𝖼(𝒪)`: `bond_moved_analytic` with the background `W = Mⁿ(U)`, its axial gauge and exponent at `c`
(`step_moved_bondHyp`), and `X(q) = Xc(a₀q.1)`, holomorphic (`Xc_analyticAt`, `pair_UN_decomp`), with
`V(q) = e^{iX(q)}W` on the bonds of `B¹(c)` near `p` (`eventually_pairBnd`, `pair_UN_decomp`). -/
theorem pair_bond_analytic [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ}, n < S.k → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ {U : Config N (SequenceAverages.N0 S)} {α₀ : ℝ}, RetainedGauge.RegularField S hG U α₀ → 0 ≤ α₀ → α₀ ≤ c →
      ∀ {a : ℝ} {p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)},
      p ∈ PairDomain hG (oldSeq S n) U a → a ≤ c → ∀ c' ∈ cO S n,
        (∀ B : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → Form1 N (nn (hS S) S.mT S.k n),
          AnalyticAt ℂ B p → AnalyticAt ℂ (fun q => Qt (Vq (hS S) S.mT S.k
            (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n)
              (cm (hS S) S.mT S.k n c') c'.1 (hS S) (B q)) p) ∧
        AnalyticAt ℂ (fun q => Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) • qc (Vq (hS S) S.mT S.k
            (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n)
              (cm (hS S) S.mT S.k n c') c'.1 (hS S))) p ∧
        (∀ B B' : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) →
            Form1 N (nn (hS S) S.mT S.k n), AnalyticAt ℂ B p → AnalyticAt ℂ B' p →
          AnalyticAt ℂ (fun q => Ct2bil (Vq (hS S) S.mT S.k
            (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n) (B q) (B' q)
              (cm (hS S) S.mT S.k n c') c'.1 (hS S)) p) := by
  obtain ⟨cS, hcS, hmb⟩ := step_moved_bondHyp hG hGc hN h hh (rM := 1) one_pos
  obtain ⟨cU, CU, hcU, hCU, hUN⟩ := pair_UN_decomp hG hN h hh
  refine ⟨min cS (cU / 3), lt_min hcS (by positivity), ?_⟩
  intro S hSh n hn hRM U α₀ hU hα₀ hα₀c a p hp hac c' hc'
  have hαS : α₀ ≤ cS := hα₀c.trans (min_le_left _ _)
  have haS : a ≤ cS := hac.trans (min_le_left _ _)
  have hαU : α₀ ≤ cU / 3 := hα₀c.trans (min_le_right _ _)
  have haU : a ≤ cU / 3 := hac.trans (min_le_right _ _)
  have hsm : α₀ / 10 + 2 * a < cU := by linarith
  obtain ⟨A, hAprop, H⟩ := hmb S hSh hn hRM hU hα₀ hαS hp haS c' hc'
  have hblk : ∀ ν z, BondBc (cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z →
      blockN S n z ⊆ S.ef ⁻¹' S.Ω n ∧ blockN S n (z + unit _ ν) ⊆ S.ef ⁻¹' S.Ω n := fun ν z hz =>
    ⟨blockN_inBc_omega S hn hRM hc' hz.1, blockN_inBc_omega S hn hRM hc' hz.2⟩
  let X : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → Form1 N (nn (hS S) S.mT S.k n) :=
    fun q => Xc S n U c' (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)
  have hXa : AnalyticAt ℂ X p := by
    have hlin : AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) p :=
      ((((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) •
        ContinuousLinearMap.fst ℂ (Form1 N (SequenceAverages.N0 S)) (Form1 N (SequenceAverages.N0 S))).analyticAt p)
    exact AnalyticAt.comp (g := Xc S n U c') (x := p)
      (Xc_analyticAt fun ν z hz => (hUN S hSh hn hU hα₀ hp.2 hsm ν z (hblk ν z hz).1 (hblk ν z hz).2).2.2) hlin
  have hXq : ∀ q, ∀ ν z, BondBc (cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z →
      X q ν z = ulfX S n U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1) ν z := fun q ν z hz =>
    restrictC_of_bond hz _
  have hdecq : ∀ q, PairBnd hG (oldSeq S n) U a q → ∀ ν z, BondBc (cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z →
      Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n ν z =
        AverageHolo.moveC (RetainedGauge.averaged S U n) (X q) ν z := by
    intro q hq ν z hz
    have hd := (hUN S hSh hn hU hα₀ hq hsm ν z (hblk ν z hz).1 (hblk ν z hz).2).1
    show _ = expU (Complex.I • X q ν z) * RetainedGauge.averaged S U n ν z
    rw [hXq q ν z hz]
    exact hd
  have hev : ∀ᶠ q in 𝓝 p, ∀ ν z, BondBc (cm (hS S) S.mT S.k n c') (hS S) c'.1 ν z →
      Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n ν z =
        AverageHolo.moveC (RetainedGauge.averaged S U n) (X q) ν z :=
    (eventually_pairBnd hG hp.2).mono fun q hq => hdecq q hq
  have H' : BondHyp G (hS S) 1 (cm (hS S) S.mT S.k n c') c'.1
      (AverageHolo.moveC (RetainedGauge.averaged S U n) (X p))
      (axialU (gExt G (RetainedGauge.averaged S U n)) (cm (hS S) S.mT S.k n c') (hS S))
      (psiForm (cm (hS S) S.mT S.k n c') (hS S) c'.1
        (axialU (gExt G (RetainedGauge.averaged S U n)) (cm (hS S) S.mT S.k n c') (hS S)) A (X p)) :=
    bondHyp_congr H (hdecq p hp.2) (fun ν z hz => by rw [psiForm_of_bond hz, psiForm_of_bond hz, hXq p ν z hz])
  refine bond_moved_analytic hXa H.u_G H.u0 H.hn (fun ν z hz => (hAprop ν z hz).1) (fun ν z hz => ?_) one_pos H'
    hev
  rw [hXq p ν z hz]
  exact (hAprop ν z hz).2

/-! ### The terms of `𝐆^{(2)}` -/

/-- **A block meeting `𝒪` has its centre in `𝒪`**: `𝒪 = Ω_{n+1}` is a union of blocks (`parent_mem_Ω_iff`), and the
parent of a site of the block of `y` is `y` (`parent_of_child`); so `(y, e₀) ∈ 𝖼(𝒪)`. -/
lemma cO_of_block (S : SeqDom) {n : ℕ} (hn : n < S.k) {y' : Site (nn (hS S) S.mT S.k (n + 1))}
    {z : Site (nn (hS S) S.mT S.k n)} (hz : Bm (up (hS S) S.mT S.k n y') (hS S) z)
    (hO : levelPoint S n z ∈ S.Ω (n + 1)) : ((0 : Fin 4), y') ∈ cO S n := by
  have hp : RetainedInteriorParentChain.parent S n z = y' := by
    have := RetainedGauge.parent_of_child S hn y' (rep (up (hS S) S.mT S.k n y') (hS S) z) hz
    rwa [StraightExtension.ofs_rep] at this
  refine Or.inl ?_
  show levelPoint S (n + 1) y' ∈ S.Ω (n + 1)
  rw [← hp]
  exact (RetainedInteriorParentChain.parent_mem_Ω_iff S hn z).2 hO

/-- **`B̃(w, x)` at a moving configuration is holomorphic**: if near `p` the configurations `V(q)` agree on the bonds
of `B¹(c)` with `e^{iX(q)}W` for a holomorphic `X`, the gauge `u` brings `W` to `e^{iA}` there, and `X(p)`, `A` are at
most `t ≤ (2²⁰(h + 1))⁻¹` there, then for an end `w` of `c`, `q ↦ B̃_{V(q)}(w, x)B(q)` is holomorphic at `p`
(`um_btil`, linear in `B`, `clm_analyticAt_of_apply`; `B̃(w, x)` reads the bonds of `B(w) ⊆ B¹(c)`). -/
theorem bond_btil_analytic [NeZero N] {G : GaugeGroup N} {n : ℕ} [NeZero n] {h : ℕ} (hh : 1 ≤ h) {y : Site n}
    {μ : Fin 4} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {W : Config N n} {u : Site n → GLN}
    {A : Form1 N n} {X : E → Form1 N n} {V : E → Config N n} {p : E} (hX : AnalyticAt ℂ X p) (hn : 4 * h + 2 ≤ n)
    (hu : ∀ z, InBc y h μ z → u z ∈ G.carrier)
    (hV : ∀ ν z, BondBc y h μ ν z → (W.gauge u) ν z = expU (Complex.I • A ν z)) {t : ℝ}
    (ht : t ≤ 1 / (2 ^ 20 * ((h : ℝ) + 1))) (hXt : ∀ ν z, BondBc y h μ ν z → ‖X p ν z‖ ≤ t)
    (hAt : ∀ ν z, BondBc y h μ ν z → ‖A ν z‖ ≤ t)
    (hev : ∀ᶠ q in 𝓝 p, ∀ ν z, BondBc y h μ ν z → V q ν z = AverageHolo.moveC W (X q) ν z)
    {w : Site n} (hw : w = y ∨ w = cPlus y μ h) (x : BlockPaths.Pts h) {B : E → Form1 N n}
    (hB : AnalyticAt ℂ B p) : AnalyticAt ℂ (fun q => Btil (V q) w h x (B q)) p := by
  have hop : AnalyticAt ℂ (fun X' => Btil (AverageHolo.moveC W X') w h x) (X p) :=
    clm_analyticAt_of_apply fun B' => (um_btil hh hn hu hV ht hXt hAt hw x B').1
  have h1 := SFAnalytic.clm_apply_analyticAt
    (AnalyticAt.comp (g := fun X' => Btil (AverageHolo.moveC W X') w h x) (f := X) (x := p) hop hX) hB
  refine h1.congr (hev.mono fun q hq => ?_)
  show Btil (AverageHolo.moveC W (X q)) w h x (B q) = Btil (V q) w h x (B q)
  rw [Btil_congr_cfg hn (V := V q) (V' := AverageHolo.moveC W (X q))
    (fun ρ z h1 h2 => hq ρ z ⟨bm_inBc hn hw h1, bm_inBc hn hw h2⟩) x]

/-- **`B̃` at `V(q) = Mⁿ(e^{ia₀q.1}U)` is holomorphic at the pairs of (iii)**, at the centre `w` of every block whose
centre lies in `𝒪` (`c = (y, e₀) ∈ 𝖼(𝒪)`): `bond_btil_analytic` with the background axial exponent at `c`
(`step_bond_axial`, `‖A_c‖ ≤ (π/2)√N·3L·2α₀`) and `X = Xc` (`‖X‖ ≤ 2C a`, `pair_UN_decomp`), both at most
`(2²⁰(h + 1))⁻¹` for `α₀`, `a` small. -/
theorem pair_btil_analytic [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ}, n < S.k → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ {U : Config N (SequenceAverages.N0 S)} {α₀ : ℝ}, RetainedGauge.RegularField S hG U α₀ → 0 ≤ α₀ → α₀ ≤ c →
      ∀ {a : ℝ} {p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)},
      p ∈ PairDomain hG (oldSeq S n) U a → a ≤ c →
      ∀ y' : Site (nn (hS S) S.mT S.k (n + 1)), ((0 : Fin 4), y') ∈ cO S n → ∀ (x : BlockPaths.Pts (hS S))
        (B : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → Form1 N (nn (hS S) S.mT S.k n)),
        AnalyticAt ℂ B p → AnalyticAt ℂ (fun q => Btil (Vq (hS S) S.mT S.k
          (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n)
            (up (hS S) S.mT S.k n y') (hS S) x (B q)) p := by
  obtain ⟨rA, hrA, hax⟩ := exists_axialGaugeAt G hGc
  obtain ⟨ε, hε, hReg⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc h hh
  obtain ⟨cU, CU, hcU, hCU, hUN⟩ := pair_UN_decomp hG hN h hh
  have hL := Lr_pos h
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  set t : ℝ := 1 / (2 ^ 20 * ((h : ℝ) + 1)) with htd
  have ht0 : 0 < t := by positivity
  set K : ℝ := Real.sqrt N * (3 * Lr h) * 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨min (min (ε / Lr h ^ 2) (rA / (K + 1))) (min (t / (Real.pi * K + 1)) (min (cU / 3) (t / (2 * (CU + 1))))),
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
    ?_⟩
  intro S hSh n hn hRM U α₀ hU hα₀ hα₀c a p hp hac y' hy' x B hB
  subst hSh
  have hLS : (S.L : ℝ) = Lr (hS S) := by simp only [Lr]; exact_mod_cast L_eq S
  have c1 : α₀ ≤ ε / Lr (hS S) ^ 2 := hα₀c.trans ((min_le_left _ _).trans (min_le_left _ _))
  have c2 : α₀ ≤ rA / (K + 1) := hα₀c.trans ((min_le_left _ _).trans (min_le_right _ _))
  have c3 : α₀ ≤ t / (Real.pi * K + 1) := hα₀c.trans ((min_le_right _ _).trans (min_le_left _ _))
  have c4 : α₀ ≤ cU / 3 := hα₀c.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have c4' : a ≤ cU / 3 := hac.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have c5 : a ≤ t / (2 * (CU + 1)) :=
    hac.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ha : 0 ≤ a := (mul_nonneg (WalkLocal.vectorBlockSpacing_pos _ 0).le (norm_nonneg _)).trans (hp.2 0 0).1.le
  have hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε := by
    rw [hLS]; have := (le_div_iff₀ (by positivity)).1 c1; linarith
  have hαA : Real.sqrt N * (3 * Lr (hS S)) * (2 * α₀) ≤ rA := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < K + 1)).1 c2
    nlinarith
  have hαt : Real.pi / 2 * (Real.sqrt N * (3 * Lr (hS S)) * (2 * α₀)) ≤ t := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < Real.pi * K + 1)).1 c3
    nlinarith [Real.pi_pos, mul_nonneg hK0 hα₀]
  have hXt : CU * (2 * a) ≤ t := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (CU + 1))).1 c5
    nlinarith [mul_nonneg hCU ha]
  have hsm : α₀ / 10 + 2 * a < cU := by linarith
  obtain ⟨A, hA, hu, -⟩ := step_bond_axial hG S U hReg hax hU hα₀ hαε hαA hRM hn ((0 : Fin 4), y') hy'
  have hblk : ∀ ν z, BondBc (cm (hS S) S.mT S.k n ((0 : Fin 4), y')) (hS S) 0 ν z →
      blockN S n z ⊆ S.ef ⁻¹' S.Ω n ∧ blockN S n (z + unit _ ν) ⊆ S.ef ⁻¹' S.Ω n := fun ν z hz =>
    ⟨blockN_inBc_omega S hn hRM hy' hz.1, blockN_inBc_omega S hn hRM hy' hz.2⟩
  let X : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → Form1 N (nn (hS S) S.mT S.k n) :=
    fun q => Xc S n U ((0 : Fin 4), y') (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)
  have hXa : AnalyticAt ℂ X p := by
    have hlin : AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) p :=
      ((((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) •
        ContinuousLinearMap.fst ℂ (Form1 N (SequenceAverages.N0 S)) (Form1 N (SequenceAverages.N0 S))).analyticAt p)
    exact AnalyticAt.comp (g := Xc S n U ((0 : Fin 4), y')) (x := p)
      (Xc_analyticAt fun ν z hz => (hUN S rfl hn hU hα₀ hp.2 hsm ν z (hblk ν z hz).1 (hblk ν z hz).2).2.2) hlin
  have hXq : ∀ q, ∀ ν z, BondBc (cm (hS S) S.mT S.k n ((0 : Fin 4), y')) (hS S) 0 ν z →
      X q ν z = ulfX S n U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1) ν z := fun q ν z hz =>
    restrictC_of_bond hz _
  have hev : ∀ᶠ q in 𝓝 p, ∀ ν z, BondBc (cm (hS S) S.mT S.k n ((0 : Fin 4), y')) (hS S) 0 ν z →
      Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n ν z =
        AverageHolo.moveC (RetainedGauge.averaged S U n) (X q) ν z := by
    refine (eventually_pairBnd hG hp.2).mono fun q hq ν z hz => ?_
    have hd := (hUN S rfl hn hU hα₀ hq hsm ν z (hblk ν z hz).1 (hblk ν z hz).2).1
    show _ = expU (Complex.I • X q ν z) * RetainedGauge.averaged S U n ν z
    rw [hXq q ν z hz]
    exact hd
  have hh1 : 1 ≤ hS S := hh
  refine bond_btil_analytic hh1 hXa ((four_h_le_nn S hn).trans' (by omega)) hu (fun ν z hz => (hA ν z hz).2.2)
    le_rfl (fun ν z hz => ?_) (fun ν z hz => (hA ν z hz).2.1.trans hαt) hev (Or.inl rfl) x hB
  rw [hXq p ν z hz]
  exact (hUN S rfl hn hU hα₀ hp.2 hsm ν z (hblk ν z hz).1 (hblk ν z hz).2).2.1.trans hXt

/-! ### The entries of the form -/

/-- **A bilinear form on finite-dimensional spaces evaluated at holomorphic arguments is holomorphic.** -/
lemma bilin_analyticAt {E F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (B : E →ₗ[ℂ] F →ₗ[ℂ] ℂ) {f : Y → E} {g : Y → F} {x : Y} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => B (f y) (g y)) x := by
  let B' : E →L[ℂ] F →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (F →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (F →L[ℂ] ℂ)).toLinearMap ∘ₗ B)
  have h1 : AnalyticAt ℂ (fun y => B' (f y)) x := AnalyticAt.comp (g := B') (x := x) (B'.analyticAt _) hf
  exact SFAnalytic.clm_apply_analyticAt h1 hg

/-- `B ↦ embB B` as a continuous linear map. -/
def embBL (S : SeqDom) (n : ℕ) :
    Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] (SequenceIndex.LBond (oldSeq S n) → Mat) :=
  LinearMap.toContinuousLinearMap
    { toFun := embB S n, map_add' := embB_add S n, map_smul' := fun c B => embB_smul S n c B }

/-- An operator family on the functions on the layer bonds is holomorphic when its values are. -/
lemma end_analyticAt {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {T : E → V →ₗ[ℂ] W} {p : E} (hT : ∀ v, AnalyticAt ℂ (fun q => T q v) p) {v : E → V} (hv : AnalyticAt ℂ v p) :
    AnalyticAt ℂ (fun q => T q (v q)) p := by
  have h : AnalyticAt ℂ (fun q => LinearMap.toContinuousLinearMap (T q)) p :=
    clm_analyticAt_of_apply fun w => hT w
  exact SFAnalytic.clm_apply_analyticAt h hv

/-- `q ↦ δ_b(M(q))` is holomorphic where `M` is (componentwise). -/
lemma deltaB_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {m : ℕ} [NeZero m]
    (b : Fin 4 × Site m) {M : E → Mat} {p : E} (hM : AnalyticAt ℂ M p) :
    AnalyticAt ℂ (fun q => deltaB (N := N) b (M q)) p := by
  classical
  refine analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun z => ?_
  simp only [deltaB_apply]
  split_ifs
  · exact hM
  · exact analyticAt_const

variable [NeZero N] {G : GaugeGroup N}

/-- **The fields of the coordinates under `C` at any `V` vanish off `𝖻(𝒪)`**: `h` takes values on the central bonds
`b₀(c)`, `c ∈ 𝖼(𝒪)`, which lie in `𝖻(𝒪)` (`central_mem_bO`). -/
lemma CmapV_deltaB_zero_off {S : SeqDom} {n : ℕ} (hn : n < S.k) (V : Config N (nn (hS S) S.mT S.k n))
    {b : Fin 4 × Site (nn (hS S) S.mT S.k n)} (hb : b ∈ bStarO S n) (Z : Mat) {ν : Fin 4}
    {z : Site (nn (hS S) S.mT S.k n)} (hνz : (ν, z) ∉ bO S n) : CmapV S n V (deltaB b Z) ν z = 0 := by
  classical
  simp only [CmapV, restrictStarV_deltaB hb, Pi.sub_apply, hmapV, Finset.sum_apply, deltaB_apply]
  rw [if_neg, Finset.sum_eq_zero, sub_zero]
  · intro c hc
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact hνz (central_mem_bO S hn c (by simpa using hc))
  · rintro ⟨rfl, rfl⟩
    exact hνz hb.1

open Classical in
/-- **`h` at a moving configuration is holomorphic** when `(Lq_c)⁻¹` and the data are, at every `c ∈ 𝖼(𝒪)`. -/
lemma hmapV_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : SeqDom} {n : ℕ}
    {V : E → Config N (nn (hS S) S.mT S.k n)} {D : E → Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) → Mat} {p : E}
    (hInv : ∀ c ∈ cO S n, AnalyticAt ℂ (fun q => Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) •
      qc (V q) (cm (hS S) S.mT S.k n c) c.1 (hS S))) p)
    (hD : ∀ c ∈ cO S n, AnalyticAt ℂ (fun q => D q c) p) :
    AnalyticAt ℂ (fun q => hmapV S n (V q) (D q)) p := by
  unfold hmapV
  refine Finset.analyticAt_fun_sum _ fun c hc => ?_
  have hc' : c ∈ cO S n := (Finset.mem_filter.1 hc).2
  exact deltaB_analyticAt _ (SFAnalytic.clm_apply_analyticAt (hInv c hc') (hD c hc'))

/-- **The bilinear form of the unit lattice at moving data is holomorphic** when its pieces are: `firstOp` and `H₁`
at each vector, the current, the arguments, `(Lq_c)⁻¹` and `C̃^{(2)}` at every `c ∈ 𝖼(𝒪)`, and `𝐆^{(2)}`. -/
lemma unitBilV_analyticAt (hG : G.LieInput) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : SeqDom}
    {n : ℕ} {ΩD : Set (Tor (ellT S.L S.mT))} {Vt : E → Config N (SequenceAverages.N0 (oldSeq S n))}
    {J : E → Form1 N (SequenceAverages.N0 (oldSeq S n))} {V : E → Config N (nn (hS S) S.mT S.k n)}
    {B B' : E → Form1 N (nn (hS S) S.mT S.k n)} {p : E}
    (hFirst : ∀ μ, AnalyticAt ℂ (fun q => firstOp hG S n ΩD (Vt q) (J q) μ) p)
    (hH1 : ∀ ν, AnalyticAt ℂ (fun q => WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD (Vt q) (J q) ν) p)
    (hJ : AnalyticAt ℂ J p) (hB : AnalyticAt ℂ B p) (hB' : AnalyticAt ℂ B' p)
    (hInv : ∀ c ∈ cO S n, AnalyticAt ℂ (fun q => Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) •
      qc (V q) (cm (hS S) S.mT S.k n c) c.1 (hS S))) p)
    (hCt2 : ∀ c ∈ cO S n, AnalyticAt ℂ (fun q => Ct2bil (V q) (B q) (B' q) (cm (hS S) S.mT S.k n c) c.1 (hS S)) p)
    (hG2 : AnalyticAt ℂ (fun q => G2bil S n (V q) (B q) (B' q)) p) :
    AnalyticAt ℂ (fun q => unitBilV hG S n ΩD (Vt q) (J q) (V q) (B q) (B' q)) p := by
  have hemb : ∀ {F : E → Form1 N (nn (hS S) S.mT S.k n)}, AnalyticAt ℂ F p →
      AnalyticAt ℂ (fun q => embB S n (F q)) p := fun hF =>
    AnalyticAt.comp (g := embBL S n) (x := p) ((embBL S n).analyticAt _) hF
  have h1 : AnalyticAt ℂ (fun q => SequenceIndex.pairLB (oldSeq S n) N (embB S n (B q))
      (firstOp hG S n ΩD (Vt q) (J q) (embB S n (B' q)))) p :=
    bilin_analyticAt _ (hemb hB) (end_analyticAt hFirst (hemb hB'))
  have hh : AnalyticAt ℂ (fun q => hmapV S n (V q)
      (fun c => Ct2bil (V q) (B q) (B' q) (cm (hS S) S.mT S.k n c) c.1 (hS S))) p :=
    hmapV_analyticAt hInv hCt2
  have h2 : AnalyticAt ℂ (fun q => ConcretePairing.pairForm1 (PairConcrete.aC (oldSeq S n))
      (WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD (Vt q) (J q)
        (embB S n (hmapV S n (V q) fun c => Ct2bil (V q) (B q) (B' q) (cm (hS S) S.mT S.k n c) c.1 (hS S))))
      (J q)) p :=
    bilin_analyticAt _ (end_analyticAt hH1 (hemb hh)) hJ
  exact (h1.sub (analyticAt_const.mul h2)).add hG2

/-- `(X, Y) ↦ tr(XY)/N` as a bilinear form. -/
def ntrB : Mat →ₗ[ℂ] Mat →ₗ[ℂ] ℂ := (LinearMap.mul ℂ Mat).compr₂ (ntrL (N := N) : Mat →L[ℂ] ℂ).toLinearMap

/-- **`𝐆^{(2)}` at moving data is holomorphic**: at the centres of the blocks whose centre lies in `𝒪` the terms are
holomorphic by hypothesis; at the others the block contains no bond of `𝖻(𝒪)` (`cO_of_block`), off which the arguments
vanish, so the terms vanish (`Btil_zero_of_block`). -/
lemma G2bil_analyticAt_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : SeqDom} {n : ℕ}
    (hn : n < S.k) (hn2 : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n) {V : E → Config N (nn (hS S) S.mT S.k n)}
    {B B' : E → Form1 N (nn (hS S) S.mT S.k n)} {p : E}
    (hB0 : ∀ q ρ z, (ρ, z) ∉ bO S n → B q ρ z = 0) (hB0' : ∀ q ρ z, (ρ, z) ∉ bO S n → B' q ρ z = 0)
    (hnear : ∀ y' : Site (nn (hS S) S.mT S.k (n + 1)), ((0 : Fin 4), y') ∈ cO S n → ∀ x : BlockPaths.Pts (hS S),
      AnalyticAt ℂ (fun q => Btil (V q) (up (hS S) S.mT S.k n y') (hS S) x (B q)) p ∧
      AnalyticAt ℂ (fun q => Btil (V q) (up (hS S) S.mT S.k n y') (hS S) x (B' q)) p) :
    AnalyticAt ℂ (fun q => G2bil S n (V q) (B q) (B' q)) p := by
  classical
  unfold G2bil
  refine Finset.analyticAt_fun_sum _ fun y' _ => Finset.analyticAt_fun_sum _ fun x _ => ?_
  by_cases hblk : ∃ ρ z, Bm (up (hS S) S.mT S.k n y') (hS S) z ∧
      Bm (up (hS S) S.mT S.k n y') (hS S) (z + unit _ ρ) ∧ (ρ, z) ∈ bO S n
  · obtain ⟨ρ, z, hz1, hz2, hzb⟩ := hblk
    have hc : ((0 : Fin 4), y') ∈ cO S n := by
      rcases hzb with h1 | h1
      · exact cO_of_block S hn hz1 h1
      · exact cO_of_block S hn hz2 h1
    obtain ⟨h1, h2⟩ := hnear y' hc x
    exact (bilin_analyticAt ntrB h1 h2).congr (Filter.Eventually.of_forall fun q => ntrL_apply _)
  · have hz : ∀ q, Btil (V q) (up (hS S) S.mT S.k n y') (hS S) x (B q) = 0 := fun q =>
      Btil_zero_of_block hn2 (V q) _ x (B q) fun ρ z h1 h2 => hB0 q ρ z fun hb => hblk ⟨ρ, z, h1, h2, hb⟩
    refine (analyticAt_const (v := (0 : ℂ))).congr (Filter.Eventually.of_forall fun q => ?_)
    show (0 : ℂ) = ntr (Btil (V q) (up (hS S) S.mT S.k n y') (hS S) x (B q) *
      Btil (V q) (up (hS S) S.mT S.k n y') (hS S) x (B' q))
    rw [hz q, zero_mul]
    simp [ntr]

/-- **`C` at a moving configuration applied to a coordinate field is holomorphic** when `Q̃` and `(Lq_c)⁻¹` are, at
every `c ∈ 𝖼(𝒪)`. -/
lemma CmapV_fld_analyticAt (hG : G.LieInput) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : SeqDom}
    {n : ℕ} {V : E → Config N (nn (hS S) S.mT S.k n)} {p : E} {Λ : Set (Tor (ellT S.L S.mT))} (k : IdxO hG S n Λ)
    (hQ : ∀ c ∈ cO S n, AnalyticAt ℂ (fun q => Qt (V q) (cm (hS S) S.mT S.k n c) c.1 (hS S)
      (restrictStarV S n (fldO hG S n Λ k))) p)
    (hInv : ∀ c ∈ cO S n, AnalyticAt ℂ (fun q => Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) •
      qc (V q) (cm (hS S) S.mT S.k n c) c.1 (hS S))) p) :
    AnalyticAt ℂ (fun q => CmapV S n (V q) (fldO hG S n Λ k)) p := by
  unfold CmapV
  exact analyticAt_const.sub (hmapV_analyticAt hInv fun c hc => (hQ c hc).const_smul (c := ((2 * hS S + 1 : ℕ) : ℂ)))

/-- **The entries of the form at the pairs from the holomorphy of the pieces**: `GamV_truncD`, `unitBilV_analyticAt`,
`CmapV_fld_analyticAt`, `G2bil_analyticAt_of`. -/
lemma entries_analytic_of (hG : G.LieInput) {S : SeqDom} {n : ℕ} (hn : n < S.k)
    (hn2 : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n) {ΩD : Set (Tor (ellT S.L S.mT))} (hW : (oldSeq S n).IsWide ΩD)
    (hm2 : 2 ≤ S.mM) (hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) {p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    (Λ : Set (Tor (ellT S.L S.mT))) (i j : IdxO hG S n Λ)
    (hF : ∀ μ, AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      firstOp hG S n ΩD (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
        (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1))) q.2 μ) p)
    (hH : ∀ ν, AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n)
        ((oldSeq S n).ef ⁻¹' ΩD) (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1))) q.2 ν) p)
    (hB : ∀ c' ∈ cO S n,
      (∀ B : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → Form1 N (nn (hS S) S.mT S.k n),
        AnalyticAt ℂ B p → AnalyticAt ℂ (fun q => Qt (Vq (hS S) S.mT S.k
          (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n)
            (cm (hS S) S.mT S.k n c') c'.1 (hS S) (B q)) p) ∧
      AnalyticAt ℂ (fun q => Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) • qc (Vq (hS S) S.mT S.k
          (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n)
            (cm (hS S) S.mT S.k n c') c'.1 (hS S))) p ∧
      (∀ B B' : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) →
          Form1 N (nn (hS S) S.mT S.k n), AnalyticAt ℂ B p → AnalyticAt ℂ B' p →
        AnalyticAt ℂ (fun q => Ct2bil (Vq (hS S) S.mT S.k
          (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n) (B q) (B' q)
            (cm (hS S) S.mT S.k n c') c'.1 (hS S)) p))
    (hBt : ∀ y' : Site (nn (hS S) S.mT S.k (n + 1)), ((0 : Fin 4), y') ∈ cO S n → ∀ (x : BlockPaths.Pts (hS S))
      (B : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → Form1 N (nn (hS S) S.mT S.k n)),
      AnalyticAt ℂ B p → AnalyticAt ℂ (fun q => Btil (Vq (hS S) S.mT S.k
        (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n)
          (up (hS S) S.mT S.k n y') (hS S) x (B q)) p) :
    AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      GamV hG S n ΩD (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) q.2
        (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n) Λ i j) p := by
  have hCm : ∀ k : IdxO hG S n Λ, AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S) => CmapV S n (Vq (hS S) S.mT S.k
        (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n) (fldO hG S n Λ k)) p :=
    fun k => CmapV_fld_analyticAt hG k (fun c hc => (hB c hc).1 _ analyticAt_const) fun c hc => (hB c hc).2.1
  have hsupp : ∀ k : IdxO hG S n Λ, ∀ q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S),
      ∀ ρ z, (ρ, z) ∉ bO S n →
      CmapV S n (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n)
        (fldO hG S n Λ k) ρ z = 0 := fun k q ρ z hρz =>
    CmapV_deltaB_zero_off hn _ (mem_bStarO_of_idxO hG k) _ hρz
  have hU2 : ∀ k l : IdxO hG S n Λ, AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S) => unitBilV hG S n ΩD
        (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
          (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1))) q.2
        (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n)
        (CmapV S n (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n)
          (fldO hG S n Λ k))
        (CmapV S n (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n)
          (fldO hG S n Λ l))) p := fun k l =>
    unitBilV_analyticAt hG hF hH analyticAt_snd (hCm k) (hCm l) (fun c hc => (hB c hc).2.1)
      (fun c hc => (hB c hc).2.2 _ _ (hCm k) (hCm l))
      (G2bil_analyticAt_of hn hn2 (hsupp k) (hsupp l) fun y' hy' x =>
        ⟨hBt y' hy' x _ (hCm k), hBt y' hy' x _ (hCm l)⟩)
  have hT := AnalyticAt.div_const (c := (2 : ℂ)) ((hU2 i j).add (hU2 j i))
  refine hT.congr (Filter.Eventually.of_forall fun q => ?_)
  exact (congrFun (congrFun (GamV_truncD hG S n ΩD hW hm2 hRM2 U
    (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1) q.2
    (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n) Λ) i) j).symm

/-- **(S3) The entries of the form are holomorphic at the pairs of (iii)**: there are `M₁, R₁, ϱ, a > 0`, depending on
`L` and `G` only, such that in the setting of a step, at a regular `U` with `Mα₀ ≤ a' ≤ a`, the entries of the kernel
`Γ(q) = GamV(e^{ia₀q.1}U, q.2, Mⁿ(e^{ia₀q.1}U))` are holomorphic at every pair `p` of `PairDomain` with `a'`, in every
direction of `(A', 𝐉)`. The form at `q` is that at `e^{i truncD(a₀q.1)}U` (`GamV_truncD`); its pieces are holomorphic:
`firstOp`, `H₁` (`pair_landau_kernels`), `C`, `h`, `C̃^{(2)}` (`pair_bond_analytic`), `𝐆^{(2)}`
(`pair_btil_analytic`, `G2bil_analyticAt_of`), and the form is bilinear in them (`unitBilV_analyticAt`). -/
theorem pair_entry_analytic (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) :
    ∃ (M₁ R₁ : ℕ) (ϱ a : ℝ), 0 < a ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) c) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RetainedGauge.RegularField S hG U α₀ →
    ∀ {a' : ℝ}, ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a' → a' ≤ a →
    ∀ p ∈ PairDomain hG (oldSeq S n) U a', ∀ (Λ : Set (Tor (ellT S.L S.mT))) (i j : IdxO hG S n Λ),
      AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        GamV hG S n ΩD (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) q.2
          (Vq (hS S) S.mT S.k (AverageHolo.moveC U (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1)) n) Λ i j) p := by
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  set h := hS R₀ with hhdef
  have hLh : R₀.L = 2 * h + 1 := SequenceAverages.L_eq R₀
  have hh1 : 1 ≤ h := by omega
  obtain ⟨M₁L, R₁L, ϱL, aL, δ, BK, Bβ, haL, hδ, hBK, hPL⟩ := pair_landau_kernels hG hGc hconn R₀
  obtain ⟨cB, hcB, hPB⟩ := pair_bond_analytic hG hGc hN h hh1
  obtain ⟨cBt, hcBt, hPBt⟩ := pair_btil_analytic hG hGc hN h hh1
  refine ⟨max M₁L (R₀.L ^ 2), max R₁L 1, ϱL, min aL (min cB cBt),
    lt_min haL (lt_min hcB hcBt), ?_⟩
  intro S n hSL hn hMM hRM6 hϱ ΩD hW hcells U α₀ hα₀ hU a' hMα ha'a p hp Λ i j
  have hhS : hS S = h := hS_eq_of_L hSL
  have hL3S : 3 ≤ S.L := S.three_le_L
  have hLpos : 0 < S.L := S.Lpos
  have hm2 : 2 ≤ S.mM := by
    have h1 : R₀.L ^ 2 ≤ S.L ^ S.mM := (le_max_right _ _).trans hMM
    rw [hSL] at h1
    exact (Nat.pow_le_pow_iff_right (by omega)).1 h1
  have hM1pos : 1 ≤ max M₁L (R₀.L ^ 2) := le_trans (Nat.one_le_pow _ _ (by omega)) (le_max_right _ _)
  have hRM6L : 6 * S.L ≤ S.R * S.L ^ S.mM := by
    have : 6 * S.L * 1 * 1 ≤ 6 * S.L * max R₁L 1 * max M₁L (R₀.L ^ 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_right _ _)) hM1pos
    omega
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := le_trans (by omega) hRM6L
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : 2 * S.L ≤ S.R * S.L ^ S.mM := le_trans (by omega) hRM6L
    exact_mod_cast this
  have hn2 : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := (four_h_le_nn S hn).trans' (by omega)
  have hM1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hLpos
  have hα₀a : α₀ ≤ a' := le_trans (le_mul_of_one_le_left hα₀.le hM1) hMα
  have haL' : a' ≤ aL := ha'a.trans (min_le_left _ _)
  have haB : a' ≤ cB := ha'a.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haBt : a' ≤ cBt := ha'a.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the Landau side
  obtain ⟨-, -, -, hFirst, hH1⟩ := hPL S n hSL hn ((le_max_left _ _).trans hMM)
    (le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (le_max_left _ _)) (le_max_left _ _)) hRM6) hϱ ΩD hW
    hcells U α₀ hα₀ hU hMα haL' p hp
  have hlam : AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      ((((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1), q.2)) p :=
    ((((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) •
      ContinuousLinearMap.fst ℂ (Form1 N (SequenceAverages.N0 S)) (Form1 N (SequenceAverages.N0 S))).prod
      (ContinuousLinearMap.snd ℂ (Form1 N (SequenceAverages.N0 S)) (Form1 N (SequenceAverages.N0 S)))).analyticAt p
  have hF : ∀ μ, AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      firstOp hG S n ΩD (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n) ((oldSeq S n).ef ⁻¹' ΩD)
        (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1))) q.2 μ) p := fun μ => by
    have h1 := (hFirst μ).comp_of_eq hlam rfl
    exact h1
  have hH : ∀ ν, AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      WalkLocal.dirichletH1 (S := oldSeq S n) hG ΩD (AverageHolo.moveC U (SFBounds.truncD (oldSeq S n)
        ((oldSeq S n).ef ⁻¹' ΩD) (((SequenceAverages.a0 (oldSeq S n) : ℝ) : ℂ) • q.1))) q.2 ν) p := fun ν => by
    have h1 := (hH1 ν).comp_of_eq hlam rfl
    exact h1
  -- the unit side
  exact entries_analytic_of hG hn hn2 hW hm2 hRM2 U Λ i j hF hH
    (hPB S hhS hn hRM4 hU hα₀.le (hα₀a.trans haB) hp haB)
    (hPBt S hhS hn hRM4 hU hα₀.le (hα₀a.trans haBt) hp haBt)

end RetainedUnit
end CoreLean
