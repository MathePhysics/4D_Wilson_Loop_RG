module

public import CoreLean.DomainPair5
public import CoreLean.DomainPair6
public import CoreLean.RegMem1
public import CoreLean.DomainPair10
public import CoreLean.DomainPair11

@[expose] public section

/-! # `lem:domain-pair`(iv)

BALABAN_CORE.tex (`959793639893`), `lem:domain-pair`(iv): "Let `□` be a cube of the step with `□₀ ⊂ Y^{∼−2}`. Then
the restriction of `q^Y` to `□₀`, with the real part `U₀`, is a representative of the set
`𝔘^c_{n+1}(□₀; 2α₀, C_dpα₁)` of Definition `def:cube-gauge`; its derived minimiser `U_{n+1,□₀}(𝐔^Y; U₀)` is the
transform of `𝐔^Y` by a gauge transformation which equals `id` at the points of the determining set of the minimal
sequence of `□₀` of the order `n + 1`; and, with the gauge of Proposition `prop:cube-gauge` and the transformation `Θ`
of Definition `def:covariant-gauge` for this representative, `(𝐔^Y)^Θ = e^{ia₀𝔥}` on the bonds of `□₀`."

The proof follows the core's three paragraphs of (iv).
* *The conditions (i)–(iii) on `□₀`.* The plaquettes of `U₀` and of `𝐔^Y` on `□₀ ⊂ Y^{∼−2}` are at most `α₀(a₀/a_{n+1})²`
  and `(1 + C₅α₁)α₀(a₀/a_{n+1})² ⩽ 2α₀(a₀/a_{n+1})²` (`domainPair_U0_bounds`, `domainPair_critical_bounds`), and
  `a_{n+1}³‖J(𝐔^Y)‖ ⩽ 2α₀` gives the second entry of the size `2α₀` with `K = 0`, `ψ = 0`, `p = J(𝐔^Y)`
  (`second_size_of_bound`). The form `𝓗` and the representation are those of `lem:layer-pair`(iv) for the sequence
  `univSeq S n` of the charts, with `C_dlα₁` (the fields of `CubePairRep` which do not involve the derived minimiser
  read the lattice only).
* *The derived minimiser.* `U_{n+1,□₀}(𝐔^Y; U₀) = (𝐔^Y)^W` on the bonds of `□₀`, with the transports `W` of the minimal
  sequence of `□₀` (`layerPair_iv_identity_base`); `W = id` at its determining points (`blockChainTransport_det_one`),
  and its hypotheses hold (`cube_derived_def`).
* *The bounds of the derived minimiser.* At the sites `x` of `□₀^{∼−2}`, `W(x) = w_B(y)^{−1}w_B(x)`
  (`cube_W_eq_wB`), so `‖W(x)‖‖W(x)^{−1}‖ ⩽ ((1 + ε)/(1 − ε))² ⩽ 1 + 8ε` with `ε = C_dlα₁ ⩽ 1/32`
  (`lem:layer-pair`(i)); the plaquettes and the current of `(𝐔^Y)^W` there are at most `(1 + 8ε)(1 + C₅α₁)α₀ ⩽ 2α₀`
  times `(a₀/a_{n+1})²` and `a_{n+1}^{−3}` (`gauge_bounds_tildeNeg_loc`, with `W ∈ G^c` by `cube_W_facts`).
* *`Θ`.* For every `(w, 𝔥)` with `U_{n+1,□₀}(𝐔^Y; U₀)^w = e^{ia₀𝔥}` on the bonds of `□₀`, `(𝐔^Y)^{wW} = e^{ia₀𝔥}` there,
  `Θ = wW` (`def:covariant-gauge`), as in `lem:layer-pair`(iv).

Form: the representative is stated for the charts of the minimal sequence of `Y` (the localised sequence of
`univSeq S n`, as `domainPair_critical_bounds`), at the restriction to `Y` of a representative of `𝔘^c_{n+1}(X)`.
* `domainPair_iv`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `((1 + ε)/(1 − ε))² ⩽ 1 + 8ε` for `0 ⩽ ε ⩽ 1/8`. -/
theorem ratio_sq_le {ε : ℝ} (h0 : 0 ≤ ε) (h8 : ε ≤ 1 / 8) :
    ((1 - ε)⁻¹ * (1 + ε)) * ((1 - ε)⁻¹ * (1 + ε)) ≤ 1 + 8 * ε := by
  have hp : 0 < 1 - ε := by linarith only [h8]
  have e : ((1 - ε)⁻¹ * (1 + ε)) * ((1 - ε)⁻¹ * (1 + ε)) = (1 + ε) ^ 2 / (1 - ε) ^ 2 := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith only [h0, h8, mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]

open Classical in
/-- **`lem:domain-pair`(iv)** (see the module documentation). -/
theorem domainPair_iv (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ cdp Cdp : ℝ, 0 < cdp ∧ 0 < Cdp ∧
    ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      (hn : n + 1 ≤ S.k) → (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (X Y : Set (Tor (ellT S.L S.mT))), Y ⊆ X → IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdp →
    ∀ (q : PairOn (N := N) S X) (Ux : SupportedConfig S (fineSet S X) N) (A'X : XBonds S X → Mat),
      PairSpaceRep Q (n + 1) X α₀ α₁ α₀ q Ux A'X →
    let SY := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Y
    let U : SupportedConfig TY Yf N := restrictSupport TY Yf (supportedConfigValue S (fineSet S X) Ux)
    let V : SupportedConfig TY Yf N := restrictSupport TY Yf (pairConfig S q)
    ∀ d : SupportChart hG SY Q.P Q.m₁_le Y U V,
    ∀ k : Fin 4 → Fin (stepQ S n), cube0 S n k ⊆ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y →
      let U₀ : Config N (SequenceAverages.N0 S) := supportedConfigValue TY Yf d.U₀
      let UY : Config N (SequenceAverages.N0 S) := d.critical
      let W₀ := derivedMinimiser S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k) U₀ UY
      CubePairRep Q (n + 1) hn (cube0 S n k) (2 * α₀) (Cdp * α₁)
        (restrictPair S (cube0 S n k) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S n k)) U₀)
        (restrictForm S (cube0 S n k) d.field) ∧
      (∃ g : Site (SequenceAverages.N0 S) → Matˣ,
        (∀ y : BPt (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)), g (crd S 0 y.val.2) = 1) ∧
        ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ → W₀ μ x = (UY.gauge g) μ x) ∧
      ∀ (w : Site (SequenceAverages.N0 S) → Matˣ) (𝔥 : Form1 N (SequenceAverages.N0 S)),
        (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
          (W₀.gauge w) μ x = expU (Complex.I • (((a0 S : ℝ) : ℂ) • 𝔥 μ x))) →
        ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
          (UY.gauge fun z => w z * blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k))
            UY z) μ x = expU (Complex.I • (((a0 S : ℝ) : ℂ) • 𝔥 μ x)) := by
  classical
  obtain ⟨cdl, Cdl, hcdl, hCdl, hLP⟩ := layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨c5, C5, hc5, hC5, h5⟩ := domainPair_critical_bounds G hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨c6, hc6, h6⟩ := domainPair_U0_bounds G hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨cX, cF, hcX, hcF, hX⟩ := layerPair_iv_identity_base G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cW, hcW, hWF⟩ := cube_W_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cD, hcD, hDD⟩ := cube_derived_def G hG hGc R₀ P₀
  obtain ⟨cA, K, hcA, -, hPair⟩ := layerPair_v_pairV G hG hGc hconn R₀ P₀ hP₀ (cax := 1) one_pos
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  set c' : ℝ := min (min cF cW) cD with hc'def
  have hc' : 0 < c' := lt_min (lt_min hcF hcW) hcD
  set cdp : ℝ := min (min (min cdl c5) (min c6 cX)) (min cA (min (c' / (Cdl + 1))
    (min (1 / (32 * (Cdl + 1))) (1 / (8 * (C5 + 1)))))) with hcdpdef
  have k1 : cdp ≤ cdl := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have k5 : cdp ≤ c5 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have k6 : cdp ≤ c6 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have kX : cdp ≤ cX := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have kA : cdp ≤ cA := (min_le_right _ _).trans (min_le_left _ _)
  have kc' : cdp ≤ c' / (Cdl + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k32 : cdp ≤ 1 / (32 * (Cdl + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have k8 : cdp ≤ 1 / (8 * (C5 + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcdp : 0 < cdp := lt_min (lt_min (lt_min hcdl hc5) (lt_min hc6 hcX)) (lt_min hcA (lt_min (by positivity)
    (lt_min (by positivity) (by positivity))))
  refine ⟨cdp, Cdl, hcdp, hCdl, ?_⟩
  intro S n Q hSL hSame hϱ hn h27 hmc hM X Y hYX hY α₀ α₁ hα₀ hα₁ hsmall q Ux A'X hR SY TY Yf U V d k hY0 U₀ UY W₀
  -- the hypotheses of `lem:layer-pair` for `univSeq S n`
  obtain ⟨hUG, hA'l, hPl, hA'b, hVeq⟩ := rep_layer_hyps S Q n hn hmc h27 hYX hα₀.le hR
  have hVeq' : V = supportMove U (fun b => formValue S X A'X b.val.1 b.val.2) :=
    funext fun b => (hVeq b).symm
  have hΩ2 : (univSeq S n hn).Ω (n + 2) = ∅ := ite_eq_right_of_eq_false _ _ (eq_false (by omega))
  obtain ⟨⟨-, hI⟩, -, -, hIV, -⟩ := hLP (univSeq S n hn) n (Q.toUniv n hn) hSL hSame hϱ hn hΩ2 h27 hmc hM
    Y hY Y (layerSupport_self (univSeq S n hn) Y) α₀ α₁ hα₀ hα₁ (hsmall.trans k1) U V (fun b => formValue S X A'X b.val.1 b.val.2) hUG hA'l hVeq' hPl hA'b
  obtain ⟨-, -, -, hw, hw8, -, hfield, -, -⟩ := hI d
  obtain ⟨-, -, -, -, hmM2, -⟩ := setting_facts G hG R₀ P₀ hP₀ (univSeq S n hn) n (Q.toUniv n hn) hSL hSame hϱ hn h27
    hmc hM Y Y hY (layerSupport_self (univSeq S n hn) Y)
  -- the smallness
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hLM : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ hL1 hmM2
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
  have hLL : (S.L : ℝ) ≤ (S.L : ℝ) ^ S.mM := (le_self_pow₀ hL1 (by norm_num : 2 ≠ 0)).trans hLM
  have hα₁c : α₁ ≤ cdp := by nlinarith only [hsmall, hM1, hα₀, hα₁]
  have hL2α₀ : (S.L : ℝ) ^ 2 * α₀ ≤ c' := by
    have h1 : (S.L : ℝ) ^ 2 * α₀ ≤ (S.L : ℝ) ^ S.mM * (α₀ + α₁) := by nlinarith only [hLM, hα₀, hα₁]
    have h2 : c' / (Cdl + 1) ≤ c' := div_le_self hc'.le (by linarith only [hCdl])
    linarith only [h1, hsmall, kc', h2]
  have hLc₁ : (S.L : ℝ) * (Cdl * α₁) ≤ c' := by
    have h1 : (S.L : ℝ) * α₁ ≤ (S.L : ℝ) ^ S.mM * (α₀ + α₁) := by nlinarith only [hLL, hα₀, hα₁, hL1]
    have h2 : (S.L : ℝ) * α₁ ≤ c' / (Cdl + 1) := h1.trans (hsmall.trans kc')
    have h3 : (Cdl + 1) * ((S.L : ℝ) * α₁) ≤ c' := by
      rw [le_div_iff₀ (by linarith only [hCdl])] at h2; linarith only [h2]
    nlinarith only [h3, hCdl, hL1, hα₁]
  have hε32 : Cdl * α₁ ≤ 1 / 32 := by
    have h1 : α₁ ≤ 1 / (32 * (Cdl + 1)) := hα₁c.trans k32
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith only [h1, hCdl, hα₁]
  have hC58 : C5 * α₁ ≤ 1 / 8 := by
    have h1 : α₁ ≤ 1 / (8 * (C5 + 1)) := hα₁c.trans k8
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith only [h1, hC5, hα₁]
  -- the geometry
  have hgs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have hMpos : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  have hsub2 : ∀ y : Site (SequenceAverages.N0 S), y ∈ fineSet S (cube0 S n k) →
      y ∈ fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y) := fun y hy => hY0 hy
  have hsub1 : ∀ y : Site (SequenceAverages.N0 S), y ∈ fineSet S (cube0 S n k) →
      S.ef y ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y := fun y hy =>
    tilde_tildeNeg_two S hgs hMpos hp Y (Or.inl (hY0 hy))
  have hc0sub : ∀ y : Site (SequenceAverages.N0 S),
      y ∈ fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 (cube0 S n k)) → y ∈ fineSet S (cube0 S n k) :=
    fun y hy => tildeNeg_subset S hgs hMpos hp _ (tilde_tildeNeg_two S hgs hMpos hp _ (Or.inl hy))
  -- the bounds of `U₀` and `𝐔^Y` on `Y^{∼−2}`
  obtain ⟨hU0P, -⟩ := h6 S n Q hSL hSame hϱ hn h27 hmc hM X Y hYX hY α₀ α₁ hα₀ hα₁ (hsmall.trans k6) q Ux A'X hR d
  obtain ⟨hUYP, hUYJ⟩ := h5 S n Q hSL hSame hϱ hn h27 hmc hM X Y hYX hY α₀ α₁ hα₀ hα₁ (hsmall.trans k5) q Ux A'X
    hR d
  have hU₀G : LatticeKappa.IsGField G U₀ := supportedConfigValue_isGField TY G Yf d.U₀ d.minimal.2.1.1
  have hPlU : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (cube0 S n k)) μ ν x →
      hs ((plaq U₀ μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2 := fun μ ν x hμν hP =>
    hU0P μ ν x hμν ⟨hsub2 _ hP.1, hsub2 _ hP.2.1, hsub2 _ hP.2.2.1, hsub2 _ hP.2.2.2⟩
  -- the field
  obtain ⟨-, dw, -, -, hBl, -⟩ := hPair (univSeq S n hn) n (Q.toUniv n hn) hSL hSame hϱ hn h27 hmc hM Y hY Y (layerSupport_self (univSeq S n hn) Y) α₀ α₁
    hα₀ hα₁ (hsmall.trans kA) U V (fun b => formValue S X A'X b.val.1 b.val.2) hUG hA'l hVeq' hPl hA'b
  have hHl : ∀ μ x, d.field μ x ∈ G.lieC := by
    obtain ⟨-, -, hAll⟩ := d.move
    exact (hAll _ d.small hBl).2.1
  have hHb : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
      d.field μ x ∈ G.lieC ∧ sp S.L S.k (n + 1) * ‖d.field μ x‖ ≤ Cdl * α₁ := fun μ x hx => by
    refine ⟨hHl μ x, ?_⟩
    have h1 := hfield x ⟨hsub1 x hx.1, tildeNeg_subset S hgs hMpos hp Y (hsub1 x hx.1)⟩ μ μ
    have e : vectorBlockSpacing (univSeq S n hn) x = sp S.L S.k (n + 1) := vectorBlockSpacing_univSeq S n hn x
    exact (le_of_eq (congrArg (fun t => t * ‖d.field μ x‖) e.symm)).trans
      ((le_add_of_nonneg_right (by positivity)).trans h1)
  -- `lem:layer-pair`(iv) for `univSeq S n`: the fields of the representative which read the lattice only
  have h8 : tildeIter S (gridSide S (S.L ^ S.mM) n) 8 (stepCube S n k) ⊆ (univSeq S n hn).Ω (n + 1) := fun x _ =>
    show x ∈ (if n + 1 ≤ n + 1 then univ else ∅) by rw [if_pos le_rfl]; trivial
  have hRepU := (hIV (n + 1) (by omega) le_rfl hn (stepCube S n k) (isScaleCube_stepCube S n k) h8 hY0 d).1
  -- the derived minimiser
  have hWeq := hX S n hn Q hSL hSame hϱ hn hΩ2 h27 hmc hM Y hY α₀ α₁ hα₀ hα₁ (hsmall.trans kX) U V
    (fun b => formValue S X A'X b.val.1 b.val.2) hUG hA'l hVeq' hPl hA'b (n + 1) (by omega) le_rfl hn (stepCube S n k)
    (isScaleCube_stepCube S n k) h8 hY0 d α₀ hα₀.le (hL2α₀.trans ((min_le_left _ _).trans (min_le_left _ _))) hPlU
  obtain ⟨-, hgc⟩ := hWF S Q hSL hSame hϱ hM (n + 1) (by omega) hn (stepCube S n k) (isScaleCube_stepCube S n k) U₀
    hU₀G α₀ (Cdl * α₁) hα₀.le (by positivity) (hL2α₀.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (hLc₁.trans ((min_le_left _ _).trans (min_le_right _ _))) hPlU d.field hHb
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, -, -, -⟩ := hP₀'
  have hR₂2 : 2 ≤ Q.P.R₂ := by rw [hSame.2.2.1]; have := R₀.three_le_L; nlinarith
  have hDef := hDD S Q hSL hSame hR₂2 hM hϱ (n + 1) (by omega) hn (stepCube S n k) (isScaleCube_stepCube S n k) U₀
    d.field α₀ (Cdl * α₁) hα₀.le (by positivity) (hL2α₀.trans (min_le_right _ _)) (hLc₁.trans (min_le_right _ _))
    hU₀G hPlU (fun μ x hx => (hHb μ x hx).2)
  set g := blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) UY with hgdef
  -- `‖g‖‖g^{−1}‖ ⩽ 1 + 8ε` on `□₀^{∼−2}`
  set ε := Cdl * α₁ with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε < 1 := by linarith only [hε32]
  have hK : ∀ x ∈ fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 (cube0 S n k)),
      ‖((g x : Matˣ) : Mat)‖ * ‖(((g x)⁻¹ : Matˣ) : Mat)‖ ≤ 1 + 8 * ε := fun x hx => by
    obtain ⟨y, hy⟩ := cube_W_eq_wB S Q n hn h27 hmc hM Y k hY0 d x hx
    have a1 := norm_inv_le_of_sub hε1 (hw y)
    have a2 := norm_le_one_add_of_sub (hw x)
    have a3 := norm_inv_le_of_sub hε1 (hw x)
    have a4 := norm_le_one_add_of_sub (hw y)
    have hi : 0 ≤ (1 - ε)⁻¹ := inv_nonneg.2 (by linarith only [hε1])
    have e1 : ((g x : Matˣ) : Mat) = (((d.wB y)⁻¹ : Matˣ) : Mat) * ((d.wB x : Matˣ) : Mat) := by
      rw [hgdef, hy, Units.val_mul]
    have e2 : (((g x)⁻¹ : Matˣ) : Mat) = (((d.wB x)⁻¹ : Matˣ) : Mat) * ((d.wB y : Matˣ) : Mat) := by
      rw [hgdef, hy, mul_inv_rev, inv_inv, Units.val_mul]
    have b1 : ‖((g x : Matˣ) : Mat)‖ ≤ (1 - ε)⁻¹ * (1 + ε) := by
      rw [e1]
      exact (norm_mul_le _ _).trans (mul_le_mul a1 a2 (norm_nonneg _) hi)
    have b2 : ‖(((g x)⁻¹ : Matˣ) : Mat)‖ ≤ (1 - ε)⁻¹ * (1 + ε) := by
      rw [e2]
      exact (norm_mul_le _ _).trans (mul_le_mul a3 a4 (norm_nonneg _) hi)
    exact (mul_le_mul b1 b2 (norm_nonneg _) (mul_nonneg hi (by linarith only [hε0]))).trans
      (ratio_sq_le hε0 (by linarith only [hε32]))
  -- the derived minimiser of the representative is `(𝐔^Y)^g` on the bonds of `□₀`
  have hW' : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
      derivedMinimiser S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) (restrictSupport S (fineSet S (cube0 S n k)) U₀))
        (pairConfig S (restrictPair S (cube0 S n k) UY (current (aC S) hG UY))) μ x = (UY.gauge g) μ x :=
    fun μ x hx => by
      rw [show pairConfig S (restrictPair S (cube0 S n k) UY (current (aC S) hG UY)) =
        supportedConfigValue S (fineSet S (cube0 S n k)) (restrictSupport S (fineSet S (cube0 S n k)) UY) from rfl,
        derivedMinimiser_restrict]
      exact hWeq μ x hx
  have hmM : 1 ≤ S.mM := le_trans (by norm_num) hmM2
  obtain ⟨hDP, hDJ⟩ := gauge_bounds_tildeNeg_loc hG S (n := n) (by omega) hmM (cube0 S n k) _ UY g hgc hK hW'
  -- the second entry
  have hUYc : ∀ μ x, UY μ x ∈ G.complexified := fun μ x =>
    moveC_mem_complexified hComplex U₀ hU₀G _ (fun μ' x' => (G.lieCSubmodule hG).smul_mem _ (hHl μ' x')) μ x
  have hJlie : ∀ μ x, current (aC S) hG UY μ x ∈ G.lieC := fun μ x => current_mem (aC S) hG hUYc μ x
  -- the numbers
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hC5' : (1 + C5 * α₁) * α₀ ≤ 2 * α₀ := by nlinarith only [hC58, hα₀]
  have hKC : (1 + 8 * ε) * ((1 + C5 * α₁) * α₀) ≤ 2 * α₀ := by
    have h1 : 1 + 8 * ε ≤ 5 / 4 := by linarith only [hε32]
    have h2 : (1 + C5 * α₁) * α₀ ≤ 9 / 8 * α₀ := by nlinarith only [hC58, hα₀]
    have h3 : 0 ≤ (1 + C5 * α₁) * α₀ := by have := mul_nonneg hC5.le hα₁.le; positivity
    nlinarith only [h1, h2, h3, hα₀, hε0]
  refine ⟨⟨hRepU.second_mem, hRepU.rep, hRepU.real_mem, fun μ ν x hμν hP => ?_, hRepU.form_mem, hRepU.form_sup,
    hRepU.form_grad, fun μ ν x hμν hP => ?_, ?_, hDef, fun μ ν x hμν hP => ?_, fun μ x hx => ?_⟩,
    ⟨g, fun y => blockChainTransport_det_one (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) UY y, hWeq⟩,
    ?_⟩
  · -- `real_plaq`
    rw [plaq_restrict_eq S (cube0 S n k) U₀ hP]
    have h1 := hPlU μ ν x hμν hP
    have h2 : 0 ≤ (a0 S / sp S.L S.k (n + 1)) ^ 2 := sq_nonneg _
    nlinarith only [h1, h2, hα₀]
  · -- `plaq_bound`
    show hs ((plaq (supportedConfigValue S (fineSet S (cube0 S n k))
      (restrictSupport S (fineSet S (cube0 S n k)) UY)) μ ν x : Mat) - 1) ≤ _
    rw [plaq_restrict_eq S (cube0 S n k) UY hP]
    have h1 := hUYP μ ν x hμν ⟨hsub2 _ hP.1, hsub2 _ hP.2.1, hsub2 _ hP.2.2.1, hsub2 _ hP.2.2.2⟩
    have h2 : 0 ≤ (a0 S / sp S.L S.k (n + 1)) ^ 2 := sq_nonneg _
    have h3 : (1 + C5 * α₁) * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2) ≤ 2 * α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hC5' h2
      linarith only [this]
    exact h1.trans h3
  · -- `second_size`
    exact second_size_of_bound S hG Q.βd (cube0 S n k) _ (current (aC S) hG UY) (by positivity) hJlie
      fun μ x hx => ((hUYJ μ x ⟨hsub2 _ hx.1, hsub2 _ hx.2⟩).trans hC5')
  · -- `derived_plaq`
    obtain ⟨hPX, hb⟩ := hDP μ ν x hP
    have h1 := hUYP μ ν x hμν ⟨hsub2 _ hPX.1, hsub2 _ hPX.2.1, hsub2 _ hPX.2.2.1, hsub2 _ hPX.2.2.2⟩
    have h2 : 0 ≤ (a0 S / sp S.L S.k (n + 1)) ^ 2 := sq_nonneg _
    have h3 : (1 + 8 * ε) * ((1 + C5 * α₁) * (α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2)) ≤
        2 * α₀ * (a0 S / sp S.L S.k (n + 1)) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hKC h2
      linarith only [this]
    exact hb.trans ((mul_le_mul_of_nonneg_left h1 (by linarith only [hε0])).trans h3)
  · -- `derived_current`
    obtain ⟨hint, hb⟩ := hDJ μ x hx
    have h1 := hUYJ μ x ⟨hsub2 _ hint.1.1, hsub2 _ hint.1.2⟩
    have hsp3 : 0 ≤ sp S.L S.k (n + 1) ^ 3 := by positivity
    calc sp S.L S.k (n + 1) ^ 3 * ‖current (aC S) hG _ μ x‖
        ≤ sp S.L S.k (n + 1) ^ 3 * ((1 + 8 * ε) * ‖current (aC S) hG UY μ x‖) :=
          mul_le_mul_of_nonneg_left hb hsp3
      _ = (1 + 8 * ε) * (sp S.L S.k (n + 1) ^ 3 * ‖current (aC S) hG UY μ x‖) := by ring
      _ ≤ (1 + 8 * ε) * ((1 + C5 * α₁) * α₀) := mul_le_mul_of_nonneg_left h1 (by linarith only [hε0])
      _ ≤ 2 * α₀ := hKC
  · -- `Θ`
    intro w 𝔥 hw' μ x hx
    have h1 := hw' μ x hx
    have e : (W₀.gauge w) μ x = w x * W₀ μ x * (w (x + unit _ μ))⁻¹ := rfl
    have h2 : W₀ μ x = (UY.gauge g) μ x := hWeq μ x hx
    rw [e, h2] at h1
    rw [← h1]
    show w x * g x * UY μ x * (w (x + unit _ μ) * g (x + unit _ μ))⁻¹ =
      w x * (g x * UY μ x * (g (x + unit _ μ))⁻¹) * (w (x + unit _ μ))⁻¹
    group

end RetainedSmallField
end CoreLean

end
