module

public import CoreLean.RemFrame
public import CoreLean.RelativeAverageLevels
public import CoreLean.RemGauge

@[expose] public section

/-! # The transports of a block at a moving configuration

`lem:remainder-local`(ii): the gauge-fixing terms `G_y` are holomorphic in the quadruple. They are formed from the
transports `trans` of the block `B¹(y)` at `V^{(n)} = Mⁿ(𝐔)` and at `e^{iB'}V^{(n)}`, which read the configuration on
the bonds of `B¹(y)` only (`trans_local`). If near `p₀` the configurations `V(p)` are `e^{iX(p)}W` on the bonds of
`B¹(c)`, `c = (y, μ)` (`moved_frame_small`), with `X` holomorphic, then the transports at `V(p)` and at
`e^{iB(p)}V(p)` are those at `e^{iX(p)}W` and `e^{iB(p)}e^{iX(p)}W`, whose values are holomorphic everywhere, and they are
holomorphic at `p₀` where the conditions `GoodAt` hold at `p₀` (`trans_analyticAt`, `goodAt_local`).
* `trans_frame_analyticAt`, `gaugeTerm_moved_analyticAt`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RelativeAverage

open BlockPaths AxialReference

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The transports of `B¹(y)` at a moving configuration and at its moves by a holomorphic form are holomorphic.** -/
theorem trans_frame_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {W : Config N n}
    {X : E → Form1 N n} {V : E → Config N n} {p₀ : E} {y : Site n} {h : ℕ} {μ : Fin 4} (hn : 4 * h + 2 ≤ n)
    (hX : AnalyticAt ℂ X p₀)
    (hev : ∀ᶠ p in 𝓝 p₀, ∀ ν z, RetainedUnit.BondBc y h μ ν z → V p ν z = AverageHolo.moveC W (X p) ν z)
    (B : E → Form1 N n) (hB : AnalyticAt ℂ B p₀) (hg : GoodAt (V p₀) y h)
    (hgB : GoodAt (AverageHolo.moveC (V p₀) (B p₀)) y h) (x : Pts h) :
    AnalyticAt ℂ (fun p => ((trans (V p) y h x : GLN) : Mat)) p₀ ∧
      AnalyticAt ℂ (fun p => ((trans (AverageHolo.moveC (V p) (B p)) y h x : GLN) : Mat)) p₀ := by
  have hBm : ∀ ν z, Bm y h z → Bm y h (z + unit n ν) → RetainedUnit.BondBc y h μ ν z :=
    fun ν z h1 h2 => ⟨Or.inl h1, Or.inl h2⟩
  -- the configurations `e^{iX(p)}W` and their moves have holomorphic values
  set Vf : E → Config N n := fun p => AverageHolo.moveC W (X p) with hVf
  have hVa : ∀ ν z, AnalyticAt ℂ (fun p => ((Vf p ν z : GLN) : Mat)) p₀ := fun ν z =>
    AnalyticAt.comp_of_eq (g := fun B' => ((AverageHolo.moveC W B' ν z : GLN) : Mat)) (f := X)
      (moveC_analyticAt W (X p₀) ν z) hX rfl
  have hVBa : ∀ ν z, AnalyticAt ℂ (fun p => ((AverageHolo.moveC (Vf p) (B p) ν z : GLN) : Mat)) p₀ := fun ν z => by
    have hc : AnalyticAt ℂ (fun p => B p ν z) p₀ :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n => Mat) z).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site n → Mat) ν)).analyticAt _ |>.comp hB
    simp only [AverageHolo.moveC, Units.val_mul, expU_val]
    exact ((NormedSpace.exp_analytic _).comp_of_eq (hc.fun_const_smul (c := Complex.I)) rfl).fun_mul (hVa ν z)
  -- at `p₀` the two configurations agree on the block
  have h0 : ∀ ν z, Bm y h z → Bm y h (z + unit n ν) → V p₀ ν z = Vf p₀ ν z := fun ν z h1 h2 =>
    hev.self_of_nhds ν z (hBm ν z h1 h2)
  have hgf : GoodAt (Vf p₀) y h := (goodAt_local hn h0).1 hg
  have hgfB : GoodAt (AverageHolo.moveC (Vf p₀) (B p₀)) y h := (goodAt_local hn fun ν z h1 h2 => by
    simp only [AverageHolo.moveC, h0 ν z h1 h2]).1 hgB
  refine ⟨?_, ?_⟩
  · refine (trans_analyticAt Vf hVa y h x (hgf.1 x) ((hgf.2 x).trans (by norm_num))).congr ?_
    filter_upwards [hev] with p hp
    rw [trans_local hn (V' := V p) fun ν z h1 h2 => (hp ν z (hBm ν z h1 h2)).symm]
  · refine (trans_analyticAt (fun p => AverageHolo.moveC (Vf p) (B p)) hVBa y h x (hgfB.1 x)
      ((hgfB.2 x).trans (by norm_num))).congr ?_
    filter_upwards [hev] with p hp
    rw [trans_local hn (V' := AverageHolo.moveC (V p) (B p)) fun ν z h1 h2 => by
      simp only [AverageHolo.moveC, hp ν z (hBm ν z h1 h2), hVf]]


open Classical in
/-- The restriction of a form to the bonds of the block `B¹(y)` (both ends in the block), extended by zero. -/
def restrictBm (y : Site n) (h : ℕ) (X : Form1 N n) : Form1 N n :=
  fun ν z => if Bm y h z ∧ Bm y h (z + unit n ν) then X ν z else 0

/-- **`G_y` reads the form on the bonds of `B¹(y)` only.** -/
lemma gaugeTerm_restrict [NeZero N] {h : ℕ} (hn : 4 * h + 2 ≤ n) (V : Config N n) (B : Form1 N n) (y : Site n) :
    gaugeTerm V B y h = gaugeTerm V (restrictBm y h B) y h := by
  unfold gaugeTerm
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [trans_local hn (V := AverageHolo.moveC V B) (V' := AverageHolo.moveC V (restrictBm y h B))
    fun ν z h1 h2 => by simp only [AverageHolo.moveC, restrictBm, if_pos (And.intro h1 h2)] x]

/-- **The restriction to a block of a family is holomorphic** if its components on the bonds of the block are. -/
lemma restrictBm_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {h : ℕ} (y : Site n)
    (X : E → Form1 N n) {p₀ : E}
    (hX : ∀ ν z, Bm y h z → Bm y h (z + unit n ν) → AnalyticAt ℂ (fun p => X p ν z) p₀) :
    AnalyticAt ℂ (fun p => restrictBm y h (X p)) p₀ := by
  classical
  refine analyticAt_pi_iff.2 fun ν => analyticAt_pi_iff.2 fun z => ?_
  by_cases hb : Bm y h z ∧ Bm y h (z + unit n ν)
  · simp only [restrictBm, if_pos hb]
    exact hX ν z hb.1 hb.2
  · simp only [restrictBm, if_neg hb]
    exact analyticAt_const

end RelativeAverage

namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialReference

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The gauge-fixing term `G_y` at `Mⁿ` of a moving configuration is holomorphic**: under the smallness at the scale
`n` on a set `Q` containing the box of `y`, `p ↦ G_y(Mⁿ(P(p)), B'(p))` is holomorphic at `p₀` for a holomorphic `B'`
where the transports of `B¹(y)` at `Mⁿ(P(p₀))` and at `e^{iB'(p₀)}Mⁿ(P(p₀))` satisfy `GoodAt`. -/
theorem gaugeTerm_moved_analyticAt [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {n : ℕ}, n ≤ S.k → ∀ {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
        {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      SmallWith G S n Q U0 B α α₁ →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : E → Config N (SequenceAverages.N0 S)) (p₀ : E),
      (∀ μ z, AnalyticAt ℂ (fun p => ((P p μ z : GLN) : Mat)) p₀) →
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → P p₀ μ x = AverageHolo.moveC U0 B μ x) →
      ∀ (y : Site (nn (hS S) S.mT S.k n)), (⋃ z ∈ DeltaP y (hS S), blockN S n z) ⊆ Q →
      ∀ (Bf : E → Form1 N (nn (hS S) S.mT S.k n)), AnalyticAt ℂ Bf p₀ →
      GoodAt (Vq (hS S) S.mT S.k (P p₀) n) y (hS S) →
      GoodAt (AverageHolo.moveC (Vq (hS S) S.mT S.k (P p₀) n) (Bf p₀)) y (hS S) →
      AnalyticAt ℂ (fun p => gaugeTerm (Vq (hS S) S.mT S.k (P p) n) (Bf p) y (hS S)) p₀ := by
  obtain ⟨c, hc, hF⟩ := moved_frame_small G hGc hN h hh (ε := 1) one_pos
  refine ⟨c, hc, fun S hSh hlev n hn Q U0 B α α₁ hα hα₁ hαc hSW E _ _ P p₀ hP hPQ y hbox Bf hBf hg hgB => ?_⟩
  obtain ⟨W, X, α', ξ, -, -, -, -, -, -, hXan, hev⟩ := hF S hSh hlev hn hα hα₁ hαc hSW P p₀ hP hPQ y 0 hbox
  have hn' : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := le_trans (by omega) (hlev n)
  exact gaugeTerm_analyticAt (fun p => Vq (hS S) S.mT S.k (P p) n) Bf y (hS S)
    (fun x => (trans_frame_analyticAt hn' hXan hev Bf hBf hg hgB x).2)
    (fun x => (trans_frame_analyticAt hn' hXan hev Bf hBf hg hgB x).1)


/-- **`G_y` at `Mⁿ` of a moving configuration with a form holomorphic on the block `B¹(y)`**: as
`gaugeTerm_moved_analyticAt`, with the form required to be holomorphic only on the bonds of `B¹(y)` (`gaugeTerm_restrict`,
`restrictBm_analyticAt`). -/
theorem gaugeTerm_moved_block_analyticAt [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {n : ℕ}, n ≤ S.k → ∀ {Q : Set (Site (SequenceAverages.N0 S))} {U0 : Config N (SequenceAverages.N0 S)}
        {B : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ < c →
      SmallWith G S n Q U0 B α α₁ →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : E → Config N (SequenceAverages.N0 S)) (p₀ : E),
      (∀ μ z, AnalyticAt ℂ (fun p => ((P p μ z : GLN) : Mat)) p₀) →
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → P p₀ μ x = AverageHolo.moveC U0 B μ x) →
      ∀ (y : Site (nn (hS S) S.mT S.k n)), (⋃ z ∈ DeltaP y (hS S), blockN S n z) ⊆ Q →
      ∀ (Bf : E → Form1 N (nn (hS S) S.mT S.k n)),
      (∀ ν z, Bm y (hS S) z → Bm y (hS S) (z + unit _ ν) → AnalyticAt ℂ (fun p => Bf p ν z) p₀) →
      GoodAt (Vq (hS S) S.mT S.k (P p₀) n) y (hS S) →
      GoodAt (AverageHolo.moveC (Vq (hS S) S.mT S.k (P p₀) n) (Bf p₀)) y (hS S) →
      AnalyticAt ℂ (fun p => gaugeTerm (Vq (hS S) S.mT S.k (P p) n) (Bf p) y (hS S)) p₀ := by
  obtain ⟨c, hc, hG⟩ := gaugeTerm_moved_analyticAt G hGc hN h hh
  refine ⟨c, hc, fun S hSh hlev n hn Q U0 B α α₁ hα hα₁ hαc hSW E _ _ P p₀ hP hPQ y hbox Bf hBf hg hgB => ?_⟩
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := le_trans (by omega) (hlev n)
  have hgB' : GoodAt (AverageHolo.moveC (Vq (hS S) S.mT S.k (P p₀) n) (restrictBm y (hS S) (Bf p₀))) y (hS S) :=
    (goodAt_local hroom fun ν z h1 h2 => by
      simp only [AverageHolo.moveC, restrictBm, if_pos (And.intro h1 h2)]).1 hgB
  have h1 := hG S hSh hlev hn hα hα₁ hαc hSW P p₀ hP hPQ y hbox (fun p => restrictBm y (hS S) (Bf p))
    (restrictBm_analyticAt y Bf hBf) hg hgB'
  refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
  exact (gaugeTerm_restrict hroom _ (Bf p) y).symm

end RetainedUnit

namespace RelativeAverage

end RelativeAverage
end CoreLean
