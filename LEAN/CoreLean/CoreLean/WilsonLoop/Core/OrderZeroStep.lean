module

public import CoreLean.StepDensity
public import CoreLean.WilsonLoop.Core.OrderZeroTerms

/-!
# The order-zero family at the background of a step

The sum of the family of order zero of a step on a torus, in the coordinates of the step.

## Main definitions

* `FluctStep.zeroTotal`: the number `log ∫ e^{-⟨A, ΓA⟩/2} dA - (N/2) log(2π/γ_r) + Σ_c 𝗓_c` of a
  step, with `N` the real dimension of the free fields.
* `FluctStep.ZeroIdentity`: the sum of a family at the background of a step is `zeroTotal`.
* `FluctStep.ZeroOrderStep`: the local clauses, the agreement in a region and the identity, for the
  family of one step.

## Main statements

* `FluctStep.zeroE_congr`: the family depends on neither the old terms, the coupling, the cut-off,
  the data nor the threshold.
* `FluctStep.sum_zeroE`: its sum over the points is the sum over the polymers.
* `zero_order_step`: the three statements hold below thresholds for `c_Γ` and `γ`, which may be
  included in the two minima of Core `thm:small-field-step` before choosing the numbers of the step.

## Implementation notes

* The Gaussian integral and the determinants are those of the step.  That together they are the
  normalisation `Z^{(j)}`, and the numbers `𝗓_c` real, needs the comparison of the two constrained
  Gaussian integrals (`Core/LevelNormalisationStep.lean`).
* The numbers `𝗓_c` are upstream's `JacF.zJ`, defined by the series of `-tr log(I + E_c)`; no
  logarithm of a complex number is taken.

## References

* [WL] `lem:zero-coupling-family`, `eq:zero-coupling-family`, Supplement `S-lem:zero-order-family`.
* Core `lem:pair-terms`, `lem:jacobian-factor`, `lem:determinant-polymers`(iii).
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity
  MultiscaleAverages RetainedGauge RetainedUnit SequenceOperators CompressedInverse
  ConcretePairing RetainedSmallField LatticePaths ActStep Contracted Contracted.Grid
  RetainedVariational ComplexGauss ConjAlgebra JacReal JacZ ParamExp

variable {N : ℕ} [NeZero N]
variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}

namespace FluctStep

variable (X : FluctStep 𝔫 𝒢 𝒞)

/-- The terms of [WL] `lem:zero-coupling-family` ignore the old action, cut-off, background
data and fluctuation threshold. Of `FluctNums` it suffices to fix the action numbers, the
walk scale, `γ` and the parameters `rM`, `CD` of `ActStep`. The latter two are kept fixed
to compare the whole walk data by proof irrelevance. The pair setting uses only `F`, `mw`
and `γ` from `FluctNums`.
Take `D = 𝒢.D` and `h = 𝒢.small` for the original geometry. -/
theorem zeroE_congr {𝔫' : FluctNums} {ρ' : RefNumbers} {a₀ a₁ E : ℝ}
    {D : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W} {h : B₃ * D.ε₁ ≤ cloc}
    {𝒞' : StepCouplings ρ' (𝒢.withD D h) a₀ a₁ E}
    (X' : FluctStep 𝔫' (𝒢.withD D h) 𝒞')
    (hrM : 𝔫'.rM = 𝔫.rM) (hCD : 𝔫'.CD = 𝔫.CD)
    (hF : 𝔫'.F = 𝔫.F) (hmw : 𝔫'.mw = 𝔫.mw) (hγ : 𝔫'.γ = 𝔫.γ) {Br : ℝ} (hBr : 1 ≤ Br) :
    X'.zeroE Br hBr = X.zeroE Br hBr := by
  cases 𝔫
  cases 𝔫'
  dsimp only at hrM hCD hF hmw hγ
  subst_vars
  rfl

open Classical in
/-- The sum in [WL] `eq:zero-coupling-family` over points is a sum over polymers. -/
theorem sum_zeroE {Br : ℝ} (hBr : 1 ≤ Br) (U : Config N (SequenceAverages.N0 𝒢.S)) :
    ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) (X.zeroE Br hBr) U z =
      ∑ W ∈ Finset.univ.filter fun W ↦ (scaleGrid 𝒢.S (n + 1)).Conn W,
        (X.Ed Br hBr (X.gs W) (currentPair 𝒢.S hG (X.gs W) U) +
          X.Zd Br hBr (X.gs W) (currentPair 𝒢.S hG (X.gs W) U)) := by
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hfin := 𝒢.S.finite_TL hj
  have h1 : ∀ z : 𝒢.Tr, regularSumAt hG (n + 1) (X.zeroE Br hBr) U z =
      ∑ W ∈ Finset.univ.filter fun W ↦ (scaleGrid 𝒢.S (n + 1)).Conn W,
        if z ∈ X.gs W then X.zeroE Br hBr (X.gs W) (currentPair 𝒢.S hG (X.gs W) U) z else 0 := by
    intro z
    refine (locDomain_sum 𝒢.S hj (fun Y ↦ X.zeroE Br hBr Y (currentPair 𝒢.S hG Y U) z) z).trans ?_
    rw [← Finset.filter_filter, Finset.sum_filter]
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.sum_congr rfl fun z _ ↦ h1 z,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun W hW ↦ ?_
  have hWc := (Finset.mem_filter.1 hW).2
  rw [← Finset.sum_filter]
  have e : ((hfin.toFinset.filter fun z ↦ z ∈ X.gs W : Finset 𝒢.Tr) : Set 𝒢.Tr) =
      𝒢.S.TL (n + 1) ∩ X.gs W := by
    ext z
    rw [Finset.mem_coe, Finset.mem_filter, hfin.mem_toFinset]
    exact Iff.rfl
  have h := X.sum_zeroE_domain hBr hWc (currentPair 𝒢.S hG (X.gs W) U)
  rw [← e, finsum_mem_coe_finset] at h
  exact h

/-- [WL] `eq:zero-coupling-family` at a torus background in step coordinates, with its additive
constant. The first two terms are the logarithm of a real number, the numbers `𝗓_c` are those of
Core `lem:jacobian-factor` at the average of the background. -/
structure ZeroIdentity (E : TermFamily (N := N) 𝒢.S) : Prop where
  /-- The free Gaussian integral is positive. -/
  pos : 0 < X.gauss
  /-- The value of the sum. -/
  total : ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)),
      regularSumAt hG (n + 1) E 𝒢.D.U z =
    ((Real.log X.gauss -
      ((Module.finrank ℝ (VR hG) * X.nBonds : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi / 𝔫.F.γr) : ℝ) :
        ℂ) +
      ∑ c : Bd 𝒢.S (n + 1), JacF.zJ hG X.avg (X.bot c) c.1 (hS 𝒢.S)

/-- **The value of the order-zero sum at the background of a step** ([WL]
`eq:zero-coupling-family` in the coordinates of the step, before its comparison with `Z^{(n)}`):
`log ∫ e^{-⟨A, ΓA⟩/2} dA - (N/2) log(2π/γ_r) + Σ_c 𝗓_c`, the right side of `ZeroIdentity.total`.
It is a number of the step alone, with no family. -/
def zeroTotal : ℂ :=
  ((Real.log X.gauss -
      ((Module.finrank ℝ (VR hG) * X.nBonds : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi / 𝔫.F.γr) : ℝ) :
        ℂ) +
    ∑ c : Bd 𝒢.S (n + 1), JacF.zJ hG X.avg (X.bot c) c.1 (hS 𝒢.S)

variable {X} in
/-- A family with the order-zero identity sums to `zeroTotal` at the background of the step. -/
theorem ZeroIdentity.total_eq_zeroTotal {E : TermFamily (N := N) 𝒢.S} (h : X.ZeroIdentity E) :
    ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)), regularSumAt hG (n + 1) E 𝒢.D.U z = X.zeroTotal :=
  h.total

/-- The order-zero counterpart of Core `thm:small-field-step`(i)–(iii), for the same step.
The identity uses this one family at every other choice of data on the torus. -/
structure ZeroOrderStep : Prop where
  /-- Core `def:regular-terms` except for covariance of the total. -/
  terms : ∃ T : WilsonLoop.LocalRegularTerms 𝒢.Q (n + 1) α₀ α₁
    (X.E₀new 𝒢.Q.Br 𝒢.Q.one_le_Br) κ, T.E = X.zeroE 𝒢.Q.Br 𝒢.Q.one_le_Br
  /-- Agreement in a region, independently of the old action. -/
  region : X.ZeroRegion
  /-- [WL] `eq:zero-coupling-family` for arbitrary data, with no matching of cut-offs. The
  numbers `𝔫` are those of the step: the family is the same for others (`zeroE_congr`), but the
  radii of the space (`SpaceRadii`) are read from them. -/
  identity : ∀ (D : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (h : B₃ * D.ε₁ ≤ cloc)
    {𝒞' : StepCouplings ρ (𝒢.withD D h) α₀ α₁ E₀} (X' : FluctStep 𝔫 (𝒢.withD D h) 𝒞'),
    X'.ZeroIdentity (X.zeroE 𝒢.Q.Br 𝒢.Q.one_le_Br)

end FluctStep

/-- Uniform thresholds for [WL] `lem:zero-coupling-family` in the coordinates of Core
`thm:small-field-step`. The potentials are used for admissibility of the background and in
upstream's `StepMap`.
Take the minimum with these thresholds before choosing `F` and `γ` for the step. -/
theorem zero_order_step {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hsimple : SimpleLie hG) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀)
    (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers}
      {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
      (_𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      0 ≤ ρ.Ct → 0 ≤ ρ.Cs → 𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb →
      2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      𝒢.Λ = univ → X.SpaceRadii 𝒢.Q.Br α₀ α₁ → mm / 2 ≤ α₀ → X.ZeroOrderStep := by
  classical
  obtain ⟨c, hc, r, hr, H⟩ := det_terms hG hGc hconn hN R₀ hR₀
  obtain ⟨c', hc', γ, hγ, H'⟩ := zero_terms hG hGc hconn hsimple hN R₀ hR₀ P₀ hP₀ hh hPG
  have hl : 0 < Real.log (1 + r) / 3 :=
    div_pos (Real.log_pos (by linarith only [hr.pos])) (by norm_num)
  refine ⟨_, lt_min hc hc', _, lt_min hl hγ, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hCt hCs hC hΓ hϱ hM hΛ hR hmm
  obtain ⟨hreg, ht⟩ := H' X 𝒱 hCt hCs (le_min_iff.mp hC).2 (le_min_iff.mp hΓ).2 hϱ hM hΛ hR
  refine ⟨ht, hreg, fun D h 𝒞' X' ↦ ?_⟩
  rw [← X.zeroE_congr X' rfl rfl rfl rfl rfl 𝒢.Q.one_le_Br]
  suffices ∀ {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞),
      𝒢.Λ = univ → X.SpaceRadii 𝒢.Q.Br α₀ α₁ →
      X.ZeroIdentity (X.zeroE 𝒢.Q.Br 𝒢.Q.one_le_Br) from
    this X' hΛ ⟨hR.pos₀, hR.pos₁, hR.sum, hR.seven, hR.three, hR.five⟩
  intro 𝒢 𝒞 X hΛ hR
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  let Br := 𝒢.Q.Br
  have hBr : 1 ≤ Br := 𝒢.Q.one_le_Br
  have hγr := (le_min_iff.mp hΓ).1
  have hterm : ∀ W ∈ Finset.univ.filter fun W ↦ (scaleGrid 𝒢.S (n + 1)).Conn W,
      X.Ed Br hBr (X.gs W) (currentPair 𝒢.S hG (X.gs W) 𝒢.D.U) =
        WalkFamilies.Ed hG (X.pset Br hBr).hmn (X.det Br hBr).ω (X.det Br hBr).K
          (X.det Br hBr).Sset ((X.pset Br hBr).cen (X.gs W)) X.qBg := by
    intro W hW
    have hWc := (Finset.mem_filter.1 hW).2
    have hd : IsLocDomain 𝒢.S (n + 1) (X.gs W) := isLocDomain_gset hj hWc
    have hsub : X.gs W ⊆ 𝒢.Λ := hΛ ▸ subset_univ _
    have hne : (X.gs W).Nonempty := by
      obtain ⟨c, hc⟩ := hWc.nonempty
      exact ⟨_, mem_iUnion₂.2 ⟨c, hc, refSite_mem_cell 𝒢.S (n + 1) c⟩⟩
    have hrep := (𝒱.clauses 𝒢).2.2.2.2.2.1 (n + 1) (by omega) le_rfl (X.gs W) hd
      (hsub.trans X.inner.sub) Br hBr α₀ α₁ hmm hR.pos₁
    have hmem : 𝒢.bg (X.gs W) ∈ pairSpace₂ 𝒢.Q (n + 1) (X.gs W) α₀ α₁ := ⟨_, _, hrep⟩
    obtain ⟨-, -, d, -⟩ := H X (le_min_iff.mp hC).1 hγr hBr hR _ hsub hd hne
    exact (d _ hmem).trans (X.Ed_bg hGc hconn hBr hsub hd.isCubeUnion
      (X.space_sub hBr hR hr hγr _ hmem))
  obtain ⟨hpos, hdet⟩ := X.sum_Ed hBr
  refine ⟨hpos, ?_⟩
  rw [X.sum_zeroE hBr, Finset.sum_add_distrib, Finset.sum_congr rfl hterm, Complex.ofReal_sub, hdet,
    add_sub_cancel_left]
  exact congrArg (_ + ·) (X.sum_Zd hBr hΛ)

end CoreLean.WalkFamilies
