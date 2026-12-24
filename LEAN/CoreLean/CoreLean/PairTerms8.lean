module

public import CoreLean.LocalUnitsHolo
public import CoreLean.RemCubeQuad
public import CoreLean.LACritQuad
public import CoreLean.SecondEntry25
public import CoreLean.PairTerms7

@[expose] public section

/-! # `lem:pair-terms`(ii): holomorphy of `𝖤^d(X; ·)` and `𝖹(X; ·)` at a fixed real part

BALABAN_CORE.tex, proof of `lem:pair-terms`, "(ii): holomorphy": "Let `q₀ = (e^{ia₀A'₀}U, 𝐉₀)` be a representative of
`𝔘^c_{n+1}(X; α₀, α₁, γ₀)`, with constants which satisfy `eq:space-admissible` and with forms `K₀`, `ψ₀`, `p₀`. The
inequalities `eq:space-admissible` being strict, they hold for `(1 + η)(α₀, α₁, γ₀)` with some `η > 0`. The condition
(i) of `def:pair-space` concerns `U` alone, and (ii) and (iii) are bounds of continuous functions of `(A', 𝐉)` at the
fixed real part `U` and the fixed forms `K₀`, `ψ₀`, with `p := 𝐉 - D^*_UK₀ - D_Uψ₀` at the interior bonds; so the pairs
`(e^{ia₀A'}U, 𝐉)` with `(A', 𝐉)` near `(A'₀, 𝐉₀)` satisfy them with the constants `(1 + η)(α₀, α₁, γ₀)` and lie in
`𝔓_X`. There `𝖤^d(X; ·)` is the value of `𝖤^d(X)` at the quadruple `(e^{ia₀A'}U, K₀, ψ₀, p'')` with
`p'' = 𝐉 - D^*_𝐔K₀ - D_𝐔ψ₀` at the interior bonds and `0` at the other bonds, which is holomorphic in `(A', 𝐉)` at the
fixed gauge field (`lem:determinant-polymers`(ii)), and `𝖹(X; ·)` is holomorphic in `A'` by (i)."

The formalisation proves this in the `𝔤^c`-valued coordinates `(A', 𝐉)` of the pairs on the bonds of `X` at a fixed real
part (`PCX`, `mkPair`): near the coordinates of a representative of a pair of `𝔓_X`, the pairs lie in `𝔓_X`
(`space_eventually`), and `𝖤^d(X; ·)` and `𝖹(X; ·)` are holomorphic there (`EdPair_analyticAt`, `ZPair_analyticAt`).
The core's last step, the passage to the manifold `(G^c)^𝖻 × (𝔤^c)^𝖻` of the pairs ("every configuration near
`e^{ia₀A'₀}U` in the complex manifold of the configurations on the bonds of `X` is `e^{ia₀A'}U` with `A'` near `A'₀`"),
needs `G^c` to be an embedded submanifold of `GL(N, ℂ)` with Lie algebra `i𝔤^c` near the identity, which is not
proved (FINDINGS F212); it is not formalised.

* The constants: `(α₀ + ε, α₁ + ε, γ₀ + ε)`, `ε > 0` with the strict inequalities `eq:space-admissible`.
* The representative at `z` (`repAt`): the real part `U`, the form `A'`, the forms `K₀`, `ψ₀`, and
  `p = p₀ + 𝐉 - 𝐉₀`; the conditions which involve `A'` and `𝐉` hold near `z₀` by the continuity of the finitely many
  quantities of the suprema (`ev_supOn_le`, the plaquettes by `moveC_analyticAt`, `moveC_inv_analyticAt`).
* The holomorphy of `𝖤^d`: the quadruple `q₁` of the representative at `z` is `(e^{ia₀A'}U, v(z))` with `v` holomorphic
  (`current_generic_analyticAt`); its projection onto the `𝔤^c`-valued quadruples agrees with it on the sites of `X`
  (`eqOn_proj`, the forms being `𝔤^c`-valued there: `K₀`, `ψ₀`, `p₀` by `def:local-divergence-form`, the differences
  along `G^c`-valued configurations by `Ad`, `Ds2_mem_at`), so that it has the same value of `𝖤^d(X)` (the walks with
  `X⁺(ω) ⊂ X` read the quadruple on `X(ω) ⊂ X`, `local_quad`) and is admissible on `X⁻` at `z₀` (`admissible_of_eqOn`);
  and `𝖤^d(X)` along the projected family is holomorphic (`Ed_analyticAtW`).
* `PCX`, `mkPair`, `RepC.coord`, `mkPair_coord`, `ev_supOn_le`, `space_eventually`, `EdPair_analyticAt`,
  `ZPair_analyticAt`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace PairTerms

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity RetainedUnit
  RetainedSmallField PairConcrete WalkFamilies MultiscaleAverages RetainedGauge BlockFormDirichlet
  RetainedVariational LatticePaths SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The `𝔤^c`-valued coordinates `(A', 𝐉)`** of the pairs on the bonds of `X` at a fixed real part. -/
abbrev PCX (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) :=
  (XBonds S X → G.lieCSubmodule hG) × (XBonds S X → G.lieCSubmodule hG)

/-- **The pair `(e^{ia₀A'}U, 𝐉)`** of the coordinates `z = (A', 𝐉)` at the real part `U`. -/
def mkPair (S : SeqDom) {X : Set (Tor (ellT S.L S.mT))} (U : SupportedConfig S (fineSet S X) N) (z : PCX hG S X) :
    PairOn (N := N) S X :=
  (fun b => expU ((Complex.I * aC S) • ((z.1 b : G.lieCSubmodule hG) : Mat)) * U b,
    fun b => ((z.2 b : G.lieCSubmodule hG) : Mat))

variable {hG}

/-- The coordinates of a representative. -/
def RepC.coord {P : Setting} {X : Set (Tor (ellT P.S.L P.S.mT))} {q : PairOn (N := N) P.S X} (C : RepC hG P q) :
    PCX hG P.S X :=
  (fun b => ⟨C.r.A' b, (GaugeGroup.mem_lieCSubmodule hG).2 (C.r.form_mem b)⟩,
    fun b => ⟨q.2 b, (GaugeGroup.mem_lieCSubmodule hG).2 (C.r.second_mem b)⟩)

lemma mkPair_coord {P : Setting} {X : Set (Tor (ellT P.S.L P.S.mT))} {q : PairOn (N := N) P.S X}
    (C : RepC hG P q) : mkPair hG P.S C.r.U C.coord = q :=
  Prod.ext (funext fun b => (C.r.rep b).symm) rfl

/-- **The eventual bound of a supremum of continuous quantities over a finite set.** -/
lemma ev_supOn_le {α E : Type*} [Finite α] [TopologicalSpace E] {P : α → Prop} {f : E → α → ℝ} {z₀ : E}
    (hf : ∀ a, ContinuousAt (fun z => f z a) z₀) (hf0 : ∀ z a, 0 ≤ f z a) {c B ε : ℝ} (hc : 0 < c)
    (h₀ : c * supOn P (f z₀) ≤ B) (hε : 0 < ε) : ∀ᶠ z in 𝓝 z₀, c * supOn P (f z) ≤ B + ε := by
  set B' := (B + ε) / c with hB'
  have hsup0 : 0 ≤ supOn P (f z₀) := supOn_nonneg (hf0 z₀)
  have hlt : supOn P (f z₀) < B' := by
    rw [hB', lt_div_iff₀ hc]; linarith
  have hB'0 : 0 ≤ B' := hsup0.trans hlt.le
  have hall : ∀ᶠ z in 𝓝 z₀, ∀ a, P a → f z a ≤ B' := by
    refine Filter.eventually_all.2 fun a => ?_
    by_cases ha : P a
    · have h1 : f z₀ a < B' := (le_supOn (f := f z₀) ha).trans_lt hlt
      filter_upwards [(hf a).eventually (gt_mem_nhds h1)] with z hz _
      exact hz.le
    · exact Filter.Eventually.of_forall fun z h => absurd h ha
  filter_upwards [hall] with z hz
  have := (supOn_le_iff hB'0).2 hz
  calc c * supOn P (f z) ≤ c * B' := mul_le_mul_of_nonneg_left this hc.le
    _ = B + ε := by rw [hB']; field_simp

/-- `BoxGaugeG` weakens as the bound grows. -/
lemma boxGaugeG_mono {S : SeqDom} {U : Config N (SequenceAverages.N0 S)} {j : ℕ} {B : CoverGridBox} {K K' : ℝ}
    (hK : K ≤ K') (h : BoxGaugeG G S U j B K) : BoxGaugeG G S U j B K' := by
  obtain ⟨v, A, h1, h2, h3, h4, h5⟩ := h
  exact ⟨v, A, h1, h2, h3, fun μ x a b => (h4 μ x a b).trans hK, fun μ ν x a b c d => (h5 μ ν x a b c d).trans hK⟩

/-- The Hilbert–Schmidt norm is continuous. -/
lemma hs_cont : Continuous (hs : Mat → ℝ) := by
  have hN : 0 < N := NeZero.pos N
  refine (LipschitzWith.of_dist_le_mul (K := 1) (f := hs) fun X Y => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
  have hx := hs_add_le (X - Y) Y
  rw [sub_add_cancel] at hx
  have hy := hs_add_le (Y - X) X
  rw [sub_add_cancel, SupportCont.hs_sub_comm Y X] at hy
  have h := hs_le_opNorm hN (X - Y)
  constructor <;> linarith only [hx, hy, h]

/-- **The backward difference at a site reads the function at the site and at its neighbour.** -/
lemma Dbw_mem_at (hG : G.LieInput) {n : ℕ} [NeZero n] (a : ℂ) {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.complexified) {l : Form0 N n}
    {μ : Fin 4} {x : Site n} (h1 : l x ∈ G.lieC) (h2 : l (x - unit n μ) ∈ G.lieC) : Dbw a U μ l x ∈ G.lieC := by
  unfold Dbw
  exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
    (GaugeGroup.Ad_mem_lieC hG (val_mem hU _) h2) h1)

/-- **`D^*_UK` at a bond reads `K` on the plaquettes of the bond.** -/
lemma Ds2_mem_at (hG : G.LieInput) {n : ℕ} [NeZero n] (a : ℂ) {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.complexified) {K : Form2 N n}
    {μ : Fin 4} {x : Site n} (hK : ∀ ν, ν ≠ μ → K ν μ x ∈ G.lieC ∧ K ν μ (x - unit n ν) ∈ G.lieC) :
    Ds2 a U K μ x ∈ G.lieC := by
  show (∑ ν, if ν ≠ μ then Dbw a U ν (K ν μ) x else 0) ∈ G.lieC
  refine (G.lieCSubmodule hG).sum_mem fun ν _ => ?_
  split_ifs with h
  · exact Dbw_mem_at hG a hU (hK ν h).1 (hK ν h).2
  · exact (G.lieCSubmodule hG).zero_mem

/-- **`D_Uψ` at a bond reads `ψ` at its ends.** -/
lemma D0_mem_at (hG : G.LieInput) {n : ℕ} [NeZero n] (a : ℂ) {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.complexified) {ψ : Form0 N n}
    {μ : Fin 4} {x : Site n} (h1 : ψ x ∈ G.lieC) (h2 : ψ (x + unit n μ) ∈ G.lieC) : D0 a U ψ μ x ∈ G.lieC := by
  show a⁻¹ • (Ad (U μ x) (ψ (x + unit n μ)) - ψ x) ∈ G.lieC
  exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
    (GaugeGroup.Ad_mem_lieC hG (hU μ x) h2) h1)

/-- **The projection onto the `𝔤^c`-valued quadruples does not change a quadruple on a set where its entries are
`𝔤^c`-valued.** -/
lemma eqOn_proj {S : SeqDom} (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) {Y : Set (Site (SequenceAverages.N0 S))}
    (h1 : ∀ μ x, x ∈ Y → x + unit _ μ ∈ Y → v.1 μ x ∈ G.lieC)
    (h2 : ∀ μ ν x, x ∈ Y → x + unit _ μ ∈ Y → x + unit _ ν ∈ Y → x + unit _ μ + unit _ ν ∈ Y → v.2.1 μ ν x ∈ G.lieC)
    (h3 : ∀ x, x ∈ Y → v.2.2.1 x ∈ G.lieC) (h4 : ∀ μ x, x ∈ Y → x + unit _ μ ∈ Y → v.2.2.2 μ x ∈ G.lieC) :
    (Quad.move U (liftQ hG (projQC hG v))).EqOn (Quad.move U v) Y := by
  refine ⟨fun x hx => projC_of_mem hG (h3 x hx), fun μ x hx hx' => ⟨?_, projC_of_mem hG (h4 μ x hx hx')⟩,
    fun μ ν x a b c d => projC_of_mem hG (h2 μ ν x a b c d)⟩
  show AverageHolo.moveC U _ μ x = AverageHolo.moveC U _ μ x
  simp only [AverageHolo.moveC, Pi.smul_apply]
  rw [show ((liftQ hG (projQC hG v)).1 μ x) = v.1 μ x from projC_of_mem hG (h1 μ x hx hx')]

section Main

variable {P : Setting} {X : Set (Tor (ellT P.S.L P.S.mT))}

variable (hG) in
/-- The form `A'` of the coordinates. -/
def coordA (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) : PCX hG S X →L[ℂ] (XBonds S X → Mat) :=
  (liftC hG (XBonds S X)).comp (ContinuousLinearMap.fst ℂ _ _)

variable (hG) in
/-- The second entry `𝐉` of the coordinates. -/
def coordJ (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) : PCX hG S X →L[ℂ] (XBonds S X → Mat) :=
  (liftC hG (XBonds S X)).comp (ContinuousLinearMap.snd ℂ _ _)

/-- The configuration of the pair of the coordinates. -/
lemma pairConfig_mkPair {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} (U : SupportedConfig S (fineSet S X) N)
    (z : PCX hG S X) : pairConfig S (mkPair hG S U z) =
      AverageHolo.moveC (supportedConfigValue S (fineSet S X) U) (aC S • formValue S X (coordA hG S X z)) :=
  pairConfig_eq_moveC _ U _ fun _ => rfl

omit [NeZero N] in
/-- A form on the bonds of `X` with values in `𝔤^c`, extended by `0`, has values in `𝔤^c`. -/
lemma formValue_mem {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {A : XBonds S X → Mat} (hA : ∀ b, A b ∈ G.lieC)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : formValue S X A μ x ∈ G.lieC := by
  unfold formValue
  split_ifs
  · exact hA _
  · exact G.lie_subset_lieC G.zero_mem_lie

/-- The entries of the configuration of the pair of the coordinates are holomorphic, and so are their inverses. -/
lemma cfg_analyticAt {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} (U : SupportedConfig S (fineSet S X) N)
    (z₀ : PCX hG S X) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun z => ((pairConfig S (mkPair hG S U z) μ x : GLN) : Mat)) z₀ ∧
      AnalyticAt ℂ (fun z => (((pairConfig S (mkPair hG S U z) μ x)⁻¹ : GLN) : Mat)) z₀ := by
  have hB := ((aC S • formValueL S X).comp (coordA hG S X)).analyticAt z₀
  simp only [pairConfig_mkPair]
  exact ⟨(RelativeAverage.moveC_analyticAt _ _ μ x).comp hB, (moveC_inv_analyticAt _ _ μ x).comp hB⟩

/-- **The pairs near the coordinates of a representative lie in `𝔓_X`**, with a representative of the same real part
and forms `K`, `ψ`, and `p + 𝐉 - 𝐉₀`. -/
theorem space_eventually (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN))
    {q : PairOn (N := N) P.S X} (C : RepC hG P q) :
    ∀ᶠ z in 𝓝 C.coord, ∃ C' : RepC hG P (mkPair hG P.S C.r.U z), C'.r.U = C.r.U ∧ C'.r.K = C.r.K ∧
      C'.r.ψ = C.r.ψ ∧ C'.r.p = C.r.p + (formValue P.S X (coordJ hG P.S X z) - formValue P.S X q.2) := by
  -- the room in `eq:space-admissible`
  set M4 : ℝ := 4 * (P.S.L : ℝ) ^ P.S.mM * P.Br with hM4
  have hM40 : 0 ≤ M4 := by have := P.hBr; positivity
  have hδ₁ : 0 < P.S.L * P.cGam' - (4 * (P.S.L : ℝ) ^ P.S.mM * P.Br * C.α₀ + 2 * C.α₁) := by
    linarith [C.adm]
  have hδ₂ : 0 < P.γ - 7 * C.γ₀ := by linarith [C.admγ]
  set ε : ℝ := min ((P.S.L * P.cGam' - (4 * (P.S.L : ℝ) ^ P.S.mM * P.Br * C.α₀ + 2 * C.α₁)) / (M4 + 3))
    ((P.γ - 7 * C.γ₀) / 8) with hεd
  have hε : 0 < ε := lt_min (div_pos hδ₁ (by linarith)) (by linarith)
  have hε1 : (M4 + 3) * ε ≤ P.S.L * P.cGam' - (4 * (P.S.L : ℝ) ^ P.S.mM * P.Br * C.α₀ + 2 * C.α₁) := by
    have := min_le_left ((P.S.L * P.cGam' - (4 * (P.S.L : ℝ) ^ P.S.mM * P.Br * C.α₀ + 2 * C.α₁)) / (M4 + 3))
      ((P.γ - 7 * C.γ₀) / 8)
    rw [← hεd, le_div_iff₀ (by linarith)] at this
    linarith
  have hε2 : 8 * ε ≤ P.γ - 7 * C.γ₀ := by
    have := min_le_right ((P.S.L * P.cGam' - (4 * (P.S.L : ℝ) ^ P.S.mM * P.Br * C.α₀ + 2 * C.α₁)) / (M4 + 3))
      ((P.γ - 7 * C.γ₀) / 8)
    rw [← hεd] at this
    linarith
  have hadmε : 4 * (P.S.L : ℝ) ^ P.S.mM * P.Br * (C.α₀ + ε) + 2 * (C.α₁ + ε) < P.S.L * P.cGam' := by
    have e : 4 * (P.S.L : ℝ) ^ P.S.mM * P.Br * (C.α₀ + ε) + 2 * (C.α₁ + ε) =
        (4 * (P.S.L : ℝ) ^ P.S.mM * P.Br * C.α₀ + 2 * C.α₁) + (M4 + 2) * ε := by rw [hM4]; ring
    have e2 : (M4 + 2) * ε = (M4 + 3) * ε - ε := by ring
    rw [e, e2]
    linarith only [hε1, hε]
  have hγε : 7 * (C.γ₀ + ε) < P.γ := by linarith
  have hsp := Lattices.sp_pos (k := P.S.k) P.S.Lpos (P.n + 1)
  set Ur := supportedConfigValue P.S (fineSet P.S X) C.r.U
  have hA : Continuous fun z : PCX hG P.S X => formValue P.S X (coordA hG P.S X z) :=
    ((formValueL P.S X).comp (coordA hG P.S X)).continuous
  have hJ : Continuous fun z : PCX hG P.S X => formValue P.S X (coordJ hG P.S X z) :=
    ((formValueL P.S X).comp (coordJ hG P.S X)).continuous
  have hA0 : formValue P.S X (coordA hG P.S X C.coord) = formValue P.S X C.r.A' := rfl
  have hJ0 : formValue P.S X (coordJ hG P.S X C.coord) = formValue P.S X q.2 := rfl
  -- (ii): the sup of the form
  have F1 : ∀ᶠ z in 𝓝 C.coord, sp P.S.L P.S.k (P.n + 1) * sup1On P.S X (formValue P.S X (coordA hG P.S X z)) ≤
      C.α₁ + ε := by
    refine ev_supOn_le (P := fun q : Fin 4 × Site (SequenceAverages.N0 P.S) => q.2 ∈ bondsOf (fineSet P.S X) q.1)
      (f := fun z q => ‖formValue P.S X (coordA hG P.S X z) q.1 q.2‖) (fun a => ?_) (fun _ _ => norm_nonneg _) hsp
      ?_ hε
    · exact ((continuous_apply a.2).comp ((continuous_apply a.1).comp hA)).norm.continuousAt
    · exact C.r.form_sup
  -- (ii): the sup of the gradient
  have F2 : ∀ᶠ z in 𝓝 C.coord, sp P.S.L P.S.k (P.n + 1) ^ 2 *
      supGradOn P.S X Ur (formValue P.S X (coordA hG P.S X z)) ≤ C.α₁ + ε := by
    refine ev_supOn_le (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 P.S) =>
        PlaqIn (fineSet P.S X) q.1 q.2.1 q.2.2)
      (f := fun z q => ‖Transports.gradU (aC P.S) Ur (formValue P.S X (coordA hG P.S X z)) (q.1, q.2.1) q.2.2‖)
      (fun a => ?_) (fun _ _ => norm_nonneg _) (by positivity) ?_ hε
    · have hg : Continuous (fun F : Form1 N (SequenceAverages.N0 P.S) =>
          ‖Transports.gradU (aC P.S) Ur F (a.1, a.2.1) a.2.2‖) := by
        unfold Transports.gradU Dfw Ad
        fun_prop
      exact (hg.comp hA).continuousAt
    · exact C.r.form_grad
  -- (iii): the plaquettes
  have F3 : ∀ᶠ z in 𝓝 C.coord, ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet P.S X) μ ν x →
      hs ((plaq (pairConfig P.S (mkPair hG P.S C.r.U z)) μ ν x : Mat) - 1) ≤
        (C.α₀ + ε) * (a0 P.S / sp P.S.L P.S.k (P.n + 1)) ^ 2 := by
    have ha2 : 0 < (a0 P.S / sp P.S.L P.S.k (P.n + 1)) ^ 2 := by
      have := SequenceAverages.a0_pos P.S; positivity
    refine Filter.eventually_all.2 fun μ => Filter.eventually_all.2 fun ν => Filter.eventually_all.2 fun x => ?_
    by_cases hp : μ ≠ ν ∧ PlaqIn (fineSet P.S X) μ ν x
    · have hval : hs (((plaq (pairConfig P.S (mkPair hG P.S C.r.U C.coord)) μ ν x : GLN) : Mat) - 1) ≤
          C.α₀ * (a0 P.S / sp P.S.L P.S.k (P.n + 1)) ^ 2 := by
        rw [mkPair_coord C]; exact C.r.plaq_bound μ ν x hp.1 hp.2
      have hcont : ContinuousAt (fun z => hs ((plaq (pairConfig P.S (mkPair hG P.S C.r.U z)) μ ν x : Mat) - 1))
          C.coord := by
        have e : ∀ z, ((plaq (pairConfig P.S (mkPair hG P.S C.r.U z)) μ ν x : GLN) : Mat) =
            ((pairConfig P.S (mkPair hG P.S C.r.U z) μ x : GLN) : Mat) *
              ((pairConfig P.S (mkPair hG P.S C.r.U z) ν (x + unit _ μ) : GLN) : Mat) *
              (((pairConfig P.S (mkPair hG P.S C.r.U z) μ (x + unit _ ν))⁻¹ : GLN) : Mat) *
              (((pairConfig P.S (mkPair hG P.S C.r.U z) ν x)⁻¹ : GLN) : Mat) := fun z => by
          rw [plaq_eq]; simp only [Units.val_mul]
        simp only [e]
        have c1 := (cfg_analyticAt C.r.U C.coord μ x).1.continuousAt
        have c2 := (cfg_analyticAt C.r.U C.coord ν (x + unit _ μ)).1.continuousAt
        have c3 := (cfg_analyticAt C.r.U C.coord μ (x + unit _ ν)).2.continuousAt
        have c4 := (cfg_analyticAt C.r.U C.coord ν x).2.continuousAt
        exact hs_cont.continuousAt.comp ((((c1.mul c2).mul c3).mul c4).sub continuousAt_const)
      have hlt : hs ((plaq (pairConfig P.S (mkPair hG P.S C.r.U C.coord)) μ ν x : Mat) - 1) <
          (C.α₀ + ε) * (a0 P.S / sp P.S.L P.S.k (P.n + 1)) ^ 2 := by
        have hεa := mul_pos hε ha2
        have e3 : (C.α₀ + ε) * (a0 P.S / sp P.S.L P.S.k (P.n + 1)) ^ 2 =
            C.α₀ * (a0 P.S / sp P.S.L P.S.k (P.n + 1)) ^ 2 + ε * (a0 P.S / sp P.S.L P.S.k (P.n + 1)) ^ 2 := by ring
        linarith only [hval, hεa, e3]
      filter_upwards [hcont.eventually (gt_mem_nhds hlt)] with z hz _ _
      exact hz.le
    · exact Filter.Eventually.of_forall fun z h1 h2 => absurd ⟨h1, h2⟩ hp
  -- (iii): the sup of `p`
  have F4 : ∀ᶠ z in 𝓝 C.coord, sp P.S.L P.S.k (P.n + 1) ^ 3 * supInteriorOn P.S X
      (C.r.p + (formValue P.S X (coordJ hG P.S X z) - formValue P.S X q.2)) ≤ C.γ₀ + ε := by
    refine ev_supOn_le (P := fun q : Fin 4 × Site (SequenceAverages.N0 P.S) =>
        IsInteriorBond P.S (fineSet P.S X) q.1 q.2)
      (f := fun z a => ‖(C.r.p + (formValue P.S X (coordJ hG P.S X z) - formValue P.S X q.2)) a.1 a.2‖)
      (fun a => ?_) (fun _ _ => norm_nonneg _) (by positivity) ?_ hε
    · exact ((continuous_const.add (((continuous_apply a.2).comp ((continuous_apply a.1).comp hJ)).sub
        continuous_const))).norm.continuousAt
    · have e : (C.r.p + (formValue P.S X (coordJ hG P.S X C.coord) - formValue P.S X q.2)) = C.r.p := by
        rw [hJ0, sub_self, add_zero]
      show sp P.S.L P.S.k (P.n + 1) ^ 3 * supInteriorOn P.S X
        (C.r.p + (formValue P.S X (coordJ hG P.S X C.coord) - formValue P.S X q.2)) ≤ C.γ₀
      rw [e]
      exact C.r.div.p_sup
  filter_upwards [F1, F2, F3, F4] with z h1 h2 h3 h4
  have hdiv : DivergenceFormsOn P.S hG P.βd X Ur (P.n + 1) (C.γ₀ + ε)
      (formValue P.S X (mkPair hG P.S C.r.U z).2) C.r.K C.r.ψ
      (C.r.p + (formValue P.S X (coordJ hG P.S X z) - formValue P.S X q.2)) :=
    { K_mem := C.r.div.K_mem
      ψ_mem := C.r.div.ψ_mem
      p_mem := fun μ x hx => (G.lieCSubmodule hG).add_mem (C.r.div.p_mem μ x hx)
        ((G.lieCSubmodule hG).sub_mem (formValue_mem (fun b => (z.2 b).2) μ x)
          (formValue_mem C.r.second_mem μ x))
      eq := fun μ x hx => by
        have h := C.r.div.eq μ x hx
        show formValue P.S X (coordJ hG P.S X z) μ x = _
        simp only [Pi.add_apply, Pi.sub_apply]
        rw [h]
        abel
      K_sup := C.r.div.K_sup.trans (by linarith)
      K_holder := C.r.div.K_holder.trans (by linarith)
      ψ_sup := C.r.div.ψ_sup.trans (by linarith)
      ψ_holder := C.r.div.ψ_holder.trans (by linarith)
      p_sup := h4
      K_skew := C.r.div.K_skew }
  let hrep : Rep hG P (C.α₀ + ε) (C.α₁ + ε) (C.γ₀ + ε) (mkPair hG P.S C.r.U z) :=
    { U := C.r.U
      A' := coordA hG P.S X z
      K := C.r.K
      ψ := C.r.ψ
      p := C.r.p + (formValue P.S X (coordJ hG P.S X z) - formValue P.S X q.2)
      second_mem := fun b => (z.2 b).2
      rep := fun _ => rfl
      real_mem := C.r.real_mem
      real_plaq := fun μ ν x hμν hx => (C.r.real_plaq μ ν x hμν hx).trans
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      boxes := fun B hB => boxGaugeG_mono (mul_le_mul_of_nonneg_left (by linarith)
        (by have := P.hBr; unfold boxSide gridSide; positivity)) (C.r.boxes B hB)
      form_mem := fun b => (z.1 b).2
      form_sup := h1
      form_grad := h2
      plaq_bound := h3
      div := hdiv
      skew := C.r.skew }
  exact ⟨⟨C.α₀ + ε, C.α₁ + ε, C.γ₀ + ε, by linarith [C.pos₀], by linarith [C.pos₁], by linarith [C.pos₂], hadmε,
    hγε, hrep⟩, rfl, rfl, rfl, rfl⟩

end Main

section Holo

variable {P : Setting} {X : Set (Tor (ellT P.S.L P.S.mT))}

variable (hG) in
/-- The indicator of the interior bonds of `X`, as a continuous linear map of the `1`-forms. -/
def intInd (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) :
    Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p μ x => if IsInteriorBond S (fineSet S X) μ x then p μ x else 0
      map_add' := fun p p' => by funext μ x; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun a p => by funext μ x; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }

/-- The value of the indicator of the interior bonds. -/
lemma intInd_apply (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (p : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    intInd S X p μ x = if IsInteriorBond S (fineSet S X) μ x then p μ x else 0 := rfl

/-- The fourth form of the quadruple `q₁` of the representative at `z` (`space_eventually`): at the interior bonds
`p₀ + 𝐉 - 𝐉₀ + D^*_UK₀ - D^*_𝐔K₀ + D_Uψ₀ - D_𝐔ψ₀`, `0` at the others. -/
def pq1 {q : PairOn (N := N) P.S X} (C : RepC hG P q) (z : PCX hG P.S X) : Form1 N (SequenceAverages.N0 P.S) :=
  fun μ x => if IsInteriorBond P.S (fineSet P.S X) μ x then
    (C.r.p + (formValue P.S X (coordJ hG P.S X z) - formValue P.S X q.2)) μ x +
      (Ds2 (aC P.S) (supportedConfigValue P.S (fineSet P.S X) C.r.U) C.r.K μ x -
        Ds2 (aC P.S) (pairConfig P.S (mkPair hG P.S C.r.U z)) C.r.K μ x) +
      (D0 (aC P.S) (supportedConfigValue P.S (fineSet P.S X) C.r.U) C.r.ψ μ x -
        D0 (aC P.S) (pairConfig P.S (mkPair hG P.S C.r.U z)) C.r.ψ μ x)
  else 0

/-- **The forms of the quadruple `q₁` of the representative at `z`**: `A'`, `K₀`, `ψ₀`, and `pq1`. -/
def formsAt {q : PairOn (N := N) P.S X} (C : RepC hG P q) (z : PCX hG P.S X) :
    Form1 N (SequenceAverages.N0 P.S) × Form2 N (SequenceAverages.N0 P.S) × Form0 N (SequenceAverages.N0 P.S) ×
      Form1 N (SequenceAverages.N0 P.S) :=
  (formValue P.S X (coordA hG P.S X z), C.r.K, C.r.ψ, pq1 C z)

/-- **The quadruple of the representative at `z` is `(e^{ia₀A'}U, formsAt z)`.** -/
lemma q1_eq_formsAt {q : PairOn (N := N) P.S X} (C : RepC hG P q) {z : PCX hG P.S X}
    (C' : RepC hG P (mkPair hG P.S C.r.U z)) (hU : C'.r.U = C.r.U) (hK : C'.r.K = C.r.K) (hψ : C'.r.ψ = C.r.ψ)
    (hp : C'.r.p = C.r.p + (formValue P.S X (coordJ hG P.S X z) - formValue P.S X q.2)) :
    C'.r.q1 = Quad.move (S := P.T) (supportedConfigValue P.S (fineSet P.S X) C.r.U) (formsAt C z) := by
  have e : pairConfig P.S (mkPair hG P.S C.r.U z) =
      AverageHolo.moveC (supportedConfigValue P.S (fineSet P.S X) C.r.U)
        (((SequenceAverages.a0 P.S : ℝ) : ℂ) • formValue P.S X (coordA hG P.S X z)) :=
    pairConfig_mkPair C.r.U z
  simp only [Rep.q1, Quad.move, formsAt, hU, hK, hψ, hp]
  congr 1

/-- **The fourth form as an image of a holomorphic function under the indicator of the interior bonds.** -/
lemma pq1_eq {q : PairOn (N := N) P.S X} (C : RepC hG P q) :
    pq1 C = fun z => intInd P.S X
      (C.r.p + (formValue P.S X (coordJ hG P.S X z) - formValue P.S X q.2) +
        (Ds2 (aC P.S) (supportedConfigValue P.S (fineSet P.S X) C.r.U) C.r.K +
          D0L (aC P.S) (supportedConfigValue P.S (fineSet P.S X) C.r.U) C.r.ψ + 0) -
        (Ds2 (aC P.S) (pairConfig P.S (mkPair hG P.S C.r.U z)) C.r.K +
          D0L (aC P.S) (pairConfig P.S (mkPair hG P.S C.r.U z)) C.r.ψ + 0)) := by
  funext z μ x
  rw [intInd_apply]
  unfold pq1
  split_ifs
  · rw [D0L_apply, D0L_apply, add_zero, add_zero]
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  · rfl

/-- **The forms of `formsAt` are `𝔤^c`-valued on the sites of `X`.** -/
lemma formsAt_mem (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {q : PairOn (N := N) P.S X}
    (C : RepC hG P q) (z : PCX hG P.S X) :
    (Quad.move (S := P.T) (supportedConfigValue P.S (fineSet P.S X) C.r.U)
      (liftQ hG (S := P.T) (projQC hG (S := P.T) (formsAt C z)))).EqOn
      (Quad.move (S := P.T) (supportedConfigValue P.S (fineSet P.S X) C.r.U) (formsAt C z)) (fineSet P.S X) := by
  have hle : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G hGc hconn
  have hUr : ∀ μ x, supportedConfigValue P.S (fineSet P.S X) C.r.U μ x ∈ G.complexified := fun μ x => by
    unfold supportedConfigValue
    split_ifs
    · exact hle (C.r.real_mem _)
    · exact G.complexified.one_mem
  have hUz : ∀ μ x, pairConfig P.S (mkPair hG P.S C.r.U z) μ x ∈ G.complexified := fun μ x => by
    show supportedConfigValue P.S (fineSet P.S X) (mkPair hG P.S C.r.U z).1 μ x ∈ G.complexified
    unfold supportedConfigValue
    split_ifs
    · exact G.complexified.mul_mem (expU_aC_mem_complexified hG P.S (z.1 _).2) (hle (C.r.real_mem _))
    · exact G.complexified.one_mem
  have hK : ∀ μ ν x, PlaqIn (fineSet P.S X) μ ν x → C.r.K μ ν x ∈ G.lieC := fun μ ν x hx => by
    by_cases h : μ = ν
    · subst h
      have h0 : C.r.K μ μ x = 0 := by
        have := C.r.skew μ μ x
        have h2 : (2 : ℂ) • C.r.K μ μ x = 0 := by rw [two_smul]; nth_rewrite 1 [this]; simp
        exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
      rw [h0]; exact G.lie_subset_lieC G.zero_mem_lie
    · exact C.r.div.K_mem μ ν x h hx
  refine eqOn_proj _ _ (fun μ x _ _ => formValue_mem (fun b => (z.1 b).2) μ x)
    (fun μ ν x a b c d => hK μ ν x ⟨a, b, c, d⟩) (fun x hx => C.r.div.ψ_mem x hx) fun μ x hx hx' => ?_
  show pq1 C z μ x ∈ G.lieC
  unfold pq1
  split_ifs with hint
  · have hKb : ∀ ν, ν ≠ μ → C.r.K ν μ x ∈ G.lieC ∧ C.r.K ν μ (x - unit _ ν) ∈ G.lieC := fun ν hν => by
      obtain ⟨h1, h2⟩ := hint.2 ν hν
      refine ⟨hK ν μ x ⟨h1.1, h1.2.2.1, h1.2.1, ?_⟩, hK ν μ (x - unit _ ν) ⟨h2.1, h2.2.2.1, h2.2.1, ?_⟩⟩
      · convert h1.2.2.2 using 1; exact add_right_comm _ _ _
      · convert h2.2.2.2 using 1; exact add_right_comm _ _ _
    have hψ1 := C.r.div.ψ_mem x hint.1.1
    have hψ2 := C.r.div.ψ_mem _ hint.1.2
    simp only [Pi.add_apply, Pi.sub_apply]
    exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem
      (C.r.div.p_mem μ x hint) ((G.lieCSubmodule hG).sub_mem (formValue_mem (fun b => (z.2 b).2) μ x)
        (formValue_mem C.r.second_mem μ x))) ((G.lieCSubmodule hG).sub_mem (Ds2_mem_at hG _ hUr hKb)
          (Ds2_mem_at hG _ hUz hKb))) ((G.lieCSubmodule hG).sub_mem (D0_mem_at hG _ hUr hψ1 hψ2)
            (D0_mem_at hG _ hUz hψ1 hψ2))
  · exact G.lie_subset_lieC G.zero_mem_lie

/-- **`lem:pair-terms`(ii), the holomorphy of `𝖤^d(X; ·)`** at a fixed real part, in the `𝔤^c`-valued coordinates
`(A', 𝐉)` of the pairs, near the coordinates of a representative of a pair of `𝔓_X`. -/
theorem EdPair_analyticAt (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (D : DetData P G)
    (hXΛ : X ⊆ D.Λ) (hZc : IsCubeUnion P.S (gridSide P.S (P.S.L ^ P.S.mM) (P.n + 1)) X)
    {q : PairOn (N := N) P.S X} (C : RepC hG P q) :
    AnalyticAt ℂ (fun z => EdPair hG P D.ω D.K D.Sset X (mkPair hG P.S C.r.U z)) C.coord := by
  have hZΩ : X ⊆ P.S.Ω (P.n + 1) := hXΛ.trans D.hΛO
  have hκ : 1 ≤ D.κ₁ := by have := D.hκ₁; linarith
  set Ur := supportedConfigValue P.S (fineSet P.S X) C.r.U
  -- the forms are holomorphic
  have hfm : AnalyticAt ℂ (formsAt C) C.coord := by
    have hU : ∀ μ x, AnalyticAt ℂ (fun z => ((pairConfig P.S (mkPair hG P.S C.r.U z) μ x : GLN) : Mat)) C.coord :=
      fun μ x => (cfg_analyticAt C.r.U C.coord μ x).1
    have hcur := current_generic_analyticAt (aC P.S) hU C.r.K C.r.ψ 0
    have hA := ((formValueL P.S X).comp (coordA hG P.S X)).analyticAt C.coord
    have hJ := ((formValueL P.S X).comp (coordJ hG P.S X)).analyticAt C.coord
    have hp : AnalyticAt ℂ (pq1 C) C.coord := by
      rw [pq1_eq C]
      exact ((intInd P.S X).analyticAt _).comp
        (((analyticAt_const.add (hJ.sub analyticAt_const)).add analyticAt_const).sub hcur)
    exact hA.prod (analyticAt_const.prod (analyticAt_const.prod hp))
  -- the projected family
  set w : PCX hG P.S X → QuadCoord hG (S := P.T) := fun z => projQC hG (S := P.T) (formsAt C z) with hw
  have hwan : AnalyticAt ℂ w C.coord := ((projQC hG (S := P.T)).analyticAt _).comp hfm
  set v₀ : Form1 N (SequenceAverages.N0 P.T) × Form2 N (SequenceAverages.N0 P.T) ×
    Form0 N (SequenceAverages.N0 P.T) × Form1 N (SequenceAverages.N0 P.T) := 0
  have hv : ∀ w' : QuadCoord hG (S := P.T), LieCQuad G (v₀ + liftQ hG (S := P.T) w') := fun w' => by
    rw [zero_add]; exact lieCQuad_liftQ hG w'
  -- admissibility at the coordinates of `C`
  have hC0 : ∃ C' : RepC hG P (mkPair hG P.S C.r.U C.coord), C'.r.U = C.r.U ∧ C'.r.K = C.r.K ∧
      C'.r.ψ = C.r.ψ ∧ C'.r.p = C.r.p + (formValue P.S X (coordJ hG P.S X C.coord) - formValue P.S X q.2) :=
    (space_eventually hGc hconn C).self_of_nhds
  obtain ⟨C₀, hU₀, hK₀, hψ₀, hp₀⟩ := hC0
  have hadm₀ := C₀.admissible hZΩ hZc
  rw [q1_eq_formsAt C C₀ hU₀ hK₀ hψ₀ hp₀] at hadm₀
  have hadm : WalkFamilies.Admissible P.hD P.RW (P.Q G) (Xminus P.T X)
      (Quad.move (S := P.T) Ur (v₀ + liftQ hG (S := P.T) (w C.coord))) := by
    rw [zero_add]
    exact GridMaps.admissible_of_eqOn D.hloc ((formsAt_mem hGc hconn C C.coord).symm.mono fun x hx => hx.1)
      hadm₀
  have hEd := Ed_analyticAtW hG P.hmn P.h4L P.hMwm P.hΩT P.hRM D.hloc D.hK D.hδ hκ D.hδM D.Sset (P.cen X) Ur v₀
    (liftQ hG (S := P.T)) hv (walks_sub_Xminus hZc) hadm
  refine (hEd.comp hwan).congr ?_
  filter_upwards [space_eventually hGc hconn C] with z ⟨C', hU', hK', hψ', hp'⟩
  show Ed hG P.hmn D.ω D.K D.Sset (P.cen X) (Quad.move (S := P.T) Ur (v₀ + liftQ hG (S := P.T) (w z))) = _
  rw [EdPair_eq hGc hconn D.hSE D.Sset hZΩ hZc C', q1_eq_formsAt C C' hU' hK' hψ' hp', zero_add]
  refine Ed_congr_terms hG P.hmn D.Sset (P.cen X) fun ι hX => ?_
  exact D.hK.local_quad ι _ _ ((formsAt_mem hGc hconn C z).mono fun x hx =>
    (P.mem_cen_union hZc).1 (hX (X_sub_Xplus P.n (D.ω ι) hx)))

/-- **`lem:pair-terms`(ii), the holomorphy of `𝖹(X; ·)`** at a fixed real part, in the coordinates of the pairs:
it depends on the form `A'` only (`zpair_props`). -/
theorem ZPair_analyticAt {P : Setting} {X : Set (Tor (ellT P.S.L P.S.mT))} {q : PairOn (N := N) P.S X}
    (C : RepC hG P q)
    (h : AnalyticAt ℂ (fun A'' : XBonds P.S X → Mat => ∑ c ∈ Finset.univ.filter
        (fun c : Fin 4 × Site (nn (hS P.S) P.S.mT P.S.k (P.n + 1)) => Xc P.S P.n (levelPoint P.S (P.n + 1) c.2) = X),
      zc hG P c (AverageHolo.moveC (supportedConfigValue P.S (fineSet P.S X) C.r.U) (aC P.S • formValue P.S X A'')))
      C.r.A') :
    AnalyticAt ℂ (fun z => ZPair hG P X (mkPair hG P.S C.r.U z)) C.coord := by
  have e : (fun z => ZPair hG P X (mkPair hG P.S C.r.U z)) = (fun A'' : XBonds P.S X → Mat => ∑ c ∈ Finset.univ.filter
      (fun c : Fin 4 × Site (nn (hS P.S) P.S.mT P.S.k (P.n + 1)) => Xc P.S P.n (levelPoint P.S (P.n + 1) c.2) = X),
      zc hG P c (AverageHolo.moveC (supportedConfigValue P.S (fineSet P.S X) C.r.U) (aC P.S • formValue P.S X A''))) ∘
        coordA hG P.S X := by
    funext z
    simp only [Function.comp_apply, ZPair, pairConfig_mkPair]
  rw [e]
  exact h.comp_of_eq ((coordA hG P.S X).analyticAt C.coord) rfl

end Holo

end PairTerms
end CoreLean
