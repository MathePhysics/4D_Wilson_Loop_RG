module

public import CoreLean.WilsonLoop.Core.ComplexAverage
public import CoreLean.WilsonLoop.Core.PairFamilies
public import CoreLean.WilsonLoop.Core.PairSpaceChart
public import CoreLean.WilsonLoop.Lattice.ChartExtension

/-!
# A function of the averages of a gauge field, continued to a space of pairs

Let `J` be a function of a gauge field `V` on a set `s` of bonds of `T^{(n)}`.  Core
`prop:box-denominator` ("The extension") replaces `V` by the averages `M^n(𝐔)` of the configuration
of a pair `(𝐔, 𝐉)` of `𝔘^c_n(X; α₀, α₁)`, `𝐔 = e^{ia₀A'}U`.  By `prop:relative-average-order` these
are `e^{iB}M^n(U)` with `‖B‖ ≤ C α₁`.  So it is enough to continue `J` in the chart
`B ↦ J(e^{iB} V)` at every `V = M^n(U)`, `U` with small plaquettes.  This file proves it: the values
do not depend on the representative, and the function of `𝐔` is holomorphic on the pairs.

## Main definitions

* `CoreLean.WilsonLoop.regularAverages`: the averages of the order `n`, on a set of bonds, of the
  gauge fields with small plaquettes in `X`.
* `CoreLean.WilsonLoop.pairAverageExponent`: the exponent `B` of `M^n(e^{ia₀A'}U)`, on a set of
  bonds.

## Main statements

* `CoreLean.WilsonLoop.HolomorphicOnSet.of_forall_exists`: the local criterion for holomorphy.
* `CoreLean.WilsonLoop.exists_pairAverageExponent`: the averages of a representative.
* `CoreLean.WilsonLoop.exists_pairExtension`: the continuation of `J` to the pairs.

## Implementation notes

* The holomorphy in the form `A'` at a fixed real part gives that on the manifold of the pairs by
  the chart of the pairs at a representative (`IsPairSpaceConfigRep.exists_differentiableOn_eq`).
  It needs the forms of slightly larger constants, hence the strict inequality `8 K α₁ < r₀`.
* Only the conditions of `def:pair-space` on the configuration are used, and that the second entry
  has values in `𝔤^c`.

## References

* Core, `prop:box-denominator` ("The extension"), `def:pair-space`, `prop:relative-average-order`,
  `lem:derived-real-part`, `lem:pair-terms`(ii).
-/

@[expose] public section

open Metric Set Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField GaugeGroup

variable {N : ℕ}

/-- **The local criterion for holomorphy on a set** (Core, sec:terms; the proof of
`lem:pair-terms`(ii)): if near every point of `D` the function agrees on the manifold `M` with a
holomorphic function of the ambient space, it is holomorphic on `D`. -/
theorem HolomorphicOnSet.of_forall_exists {P E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {e : P → E} {M D : Set P} {f : P → F}
    (h : ∀ q ∈ D, ∃ V ∈ 𝓝 (e q), ∃ H : E → F, DifferentiableOn ℂ H V ∧
      ∀ p ∈ M, e p ∈ V → f p = H (e p)) : HolomorphicOnSet e M D f := by
  choose! V hV H hH hf using h
  refine ⟨⋃ q ∈ D, interior (V q), isOpen_biUnion fun _ _ ↦ isOpen_interior,
    image_subset_iff.2 fun q hq ↦ mem_biUnion hq (mem_interior_iff_mem_nhds.2 (hV q hq)), f,
    fun _ _ ↦ rfl, fun p _ hp ↦ ?_⟩
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 hp
  exact ⟨V q, mem_interior_iff_mem_nhds.1 hpq, H q, hH q hq, fun p' hp' hV' _ ↦ hf q hq p' hp' hV'⟩

variable {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}

variable (C) in
/-- **The averages of the order `n`, on the bonds of `s`, of the gauge fields with small plaquettes
in `X`**: `|U(∂p) - 1| ≤ α₀ (a₀/a_n)²` for the plaquettes `p` of `X`, as for the real parts of
`def:pair-space`(i). -/
def regularAverages [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hn : n ≤ C.k)
    (X : Finset (Site C.size)) (s : Finset (Fin 4 × Site (C.cellNum n))) (α₀ : ℝ) :
    Set (s → G.carrier) :=
  {V | ∃ U : GField G C.size, (∀ p ∈ plaquettesIn X,
    (plaqDev U p : ℝ) ≤ α₀ * (C.spacing 0 / C.spacing n) ^ 2) ∧
      V = fun b ↦ fieldAverage C.toScales hr n hn U b.1.1 b.1.2}

/-- **The exponent `B` of `M^n(e^{ia₀A}U)` on the bonds of `s`**, as a field with values in `𝔤^c`
(Core, `prop:relative-average-order`(vi)). -/
def pairAverageExponent (hG : G.LieInput) (hn : n ≤ C.k)
    (s : Finset (Fin 4 × Site (C.cellNum n))) (U : GField G C.size) (A : Form1 N C.size) :
    s → G.lieCSubmodule hG :=
  projL hG fun b ↦ C.averageExponent n hn U.toConfig ((C.spacing 0 : ℂ) • A) b.1

variable [NeZero N] [CompactSpace G.carrier]

/-- **The averages of the configuration of a representative** (Core, `prop:box-denominator`, "The
extension", from `prop:relative-average-order`(vi)): there are `c > 0` and `K ≥ 0`, depending on
`G`, `r` and `L`, such that for a representative `𝐔 = e^{ia₀A'}U` of a pair on a union `X` of cells
of `T^{(n)}` with the conditions of `def:pair-space` on the configuration, `α₀, α₁ ≤ c`, the average
at a bond of `T^{(n)}` in `X` is `M^n(𝐔) = e^{iB}M^n(U)` with `‖B‖_∞ ≤ K α₁`, and `B` is holomorphic
in the form at `A'`. -/
theorem exists_pairAverageExponent {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {hn : n ≤ C.k}
      {X : Finset (Site C.size)}, (C.cells n hn).IsUnion X →
      ∀ {s : Finset (Fin 4 × Site (C.cellNum n))}, s ⊆ C.bondsWithin n hn X →
      ∀ {Br α₀ α₁ : ℝ} {q : PairOn N X} {U : SupportField G X} {A : Form1 N C.size},
        0 ≤ α₀ → α₀ ≤ c → 0 ≤ α₁ → α₁ ≤ c → IsPairSpaceConfigRep C G Br n α₀ α₁ q U A →
        (∀ b : s, C.complexAverage n hn q.toConfig b.1.1 b.1.2 =
          expU (Complex.I • (pairAverageExponent hG hn s (U.extend 1) A b).1) *
            fieldAverage C.toScales hr n hn (U.extend 1) b.1.1 b.1.2) ∧
        ‖pairAverageExponent hG hn s (U.extend 1) A‖ ≤ K * α₁ ∧
        DifferentiableAt ℂ (pairAverageExponent hG hn s (U.extend 1)) A := by
  by_cases hL : ∃ C : CubeSystem, C.L = L
  swap
  · exact ⟨1, one_pos, 0, le_rfl, fun {C} hC ↦ absurd ⟨C, hC⟩ hL⟩
  obtain ⟨C₀, rfl⟩ := hL
  have hh : 1 ≤ C₀.blockRadius := by
    have := C₀.three_le_L
    have := C₀.L_eq_two_mul_blockRadius_add_one
    omega
  obtain ⟨c₁, hc₁, K, hK, H₁⟩ := exists_isAverageExponent G.isClosed_mats hh
  obtain ⟨c₂, hc₂, H₂⟩ := exists_fieldAverage_eq_complexAverage hr hh
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, K, hK, ?_⟩
  intro C hCL n hn X hX s hs Br α₀ α₁ q U A hα₀ hα₀c hα₁ hα₁c h
  have hS : C.blockRadius = C₀.blockRadius := by unfold Scales.blockRadius; rw [hCL]
  have hmT : 2 ≤ C.mT := by have := C.eM_le_mT; have := C.eM₂_add_two_le; omega
  have hcells : ∀ b ∈ s, C.bondCells hn b ⊆ X := fun b hb ↦
    Scales.bondCells_subset _ hn hX (Scales.mem_bondsWithin.1 (hs hb)).1
      (Scales.mem_bondsWithin.1 (hs hb)).2
  have hpl : ∀ b ∈ s, C.PlaqLeOnBlocks hn b (U.extend 1) α₀ := fun b hb ↦
    .of_forall_mem_plaquettesIn hX hα₀ (fun p hp ↦ h.plaq_le_of_mem hp) (hs hb)
  have key : ∀ b ∈ s, IsAverageExponent G C.toScales n hn (U.extend 1).toConfig
      ((C.spacing 0 : ℂ) • A) b (K * α₁) := fun b hb ↦
    H₁ hS hmT hα₀ (hα₀c.trans (min_le_left _ _)) (hα₁c.trans (min_le_left _ _)) (hpl b hb)
      (fun c hc ↦ (G.lieCSubmodule hG).smul_mem _
        (h.form_mem c (bondsIn_mono (hcells b hb) hc)))
      (Scales.normLeOnBlocks_spacing_smul_iff.2 fun ν x hx hx' ↦
        h.form_le (ν, x) (mem_bondsIn.2 ⟨hcells b hb hx, hcells b hb hx'⟩))
  have hval : ∀ b : s, (pairAverageExponent hG hn s (U.extend 1) A b).1 =
      C.averageExponent n hn (U.extend 1).toConfig ((C.spacing 0 : ℂ) • A) b.1 := fun b ↦
    lieCProj_coe hG (key b b.2).mem_lieC
  refine ⟨fun b ↦ ?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b ↦ ?_, ?_⟩
  · rw [hval, H₂ hS hα₀ (hα₀c.trans (min_le_right _ _)) (hpl b b.2),
      ← (key b b.2).complexAverage_eq]
    exact Scales.complexAverage_congr (h.eqOnBondsIn_moveC.mono (hcells b b.2))
  · exact (congrArg norm (hval b)).trans_le (key b b.2).norm_le
  · refine (projL hG).differentiableAt.comp A (differentiableAt_pi.2 fun b ↦ ?_)
    exact (key b b.2).analyticAt.differentiableAt.comp A
      (differentiableAt_id.const_smul (C.spacing 0 : ℂ))

/-- **A function of the averages of a gauge field continues to the pairs** (Core,
`prop:box-denominator`, "The extension"): there are `c > 0` and `K ≥ 0`, depending on `G`, `r` and
`L`, with the following property.  Let `s` be a set of bonds of `T^{(n)}` in a union `X` of cells,
and `J` a function of the gauge fields on `s` which has, at every average `V = M^n(U)` of a gauge
field with plaquettes at most `α₀ (a₀/a_n)²` in `X`, a holomorphic extension `F V` in the chart
`B ↦ e^{iB}V` on `‖B‖_∞ < r₀`.  If `α₀, α₁ ≤ c` and `8 K α₁ < r₀`, there is a function `I` of the
configurations on the bonds of `X` such that on every set `D` of pairs with the conditions of
`def:pair-space` for the constants `α₀`, `α₁`

* `I` is holomorphic in the sense of `PairOn.HolomorphicOn`;
* at a gauge field `U`, `I` is `J` at the averages of `U`;
* every value of `I` is a value `F V B` with `‖B‖_∞ ≤ K α₁`. -/
theorem exists_pairExtension {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {hn : n ≤ C.k}
      {X : Finset (Site C.size)}, (C.cells n hn).IsUnion X →
      ∀ {s : Finset (Fin 4 × Site (C.cellNum n))}, s ⊆ C.bondsWithin n hn X →
      ∀ {α₀ α₁ r₀ : ℝ}, 0 ≤ α₀ → α₀ ≤ c → 0 ≤ α₁ → α₁ ≤ c → 8 * (K * α₁) < r₀ →
      ∀ {J : (s → G.carrier) → ℂ} {F : (s → G.carrier) → (s → G.lieCSubmodule hG) → ℂ},
        (∀ V ∈ regularAverages C hr hn X s α₀, IsChartExtension J V r₀ (F V)) →
      ∃ I : (bondsIn X → (Matrix (Fin N) (Fin N) ℂ)ˣ) → ℂ, ∀ {Br : ℝ} {D : Set (PairOn N X)},
        0 ≤ Br → (∀ q ∈ D, ∃ U A, IsPairSpaceConfigRep C G Br n α₀ α₁ q U A) →
        (∀ q ∈ D, ∀ b, q.J b ∈ G.lieC) →
        PairOn.HolomorphicOn G D (fun q ↦ I q.U) ∧
        (∀ q ∈ D, ∀ U : GField G C.size, (∀ b, q.U b = U b.1.1 b.1.2) →
          I q.U = J fun b ↦ fieldAverage C.toScales hr n hn U b.1.1 b.1.2) ∧
        ∀ q ∈ D, ∃ V ∈ regularAverages C hr hn X s α₀, ∃ B, ‖B‖ ≤ K * α₁ ∧ I q.U = F V B := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_common_chartExtension (hG := hG) G.isClosed_mats
  obtain ⟨c₂, hc₂, K, hK, H₂⟩ := exists_pairAverageExponent hr hG L
  by_cases hL : ∃ C : CubeSystem, C.L = L
  swap
  · exact ⟨1, one_pos, 0, le_rfl, fun {C} hC ↦ absurd ⟨C, hC⟩ hL⟩
  obtain ⟨C₀, rfl⟩ := hL
  have hh : 1 ≤ C₀.blockRadius := by
    have := C₀.three_le_L
    have := C₀.L_eq_two_mul_blockRadius_add_one
    omega
  obtain ⟨c₃, hc₃, H₃⟩ := exists_fieldAverage_eq_complexAverage hr hh
  refine ⟨min (min (c₂ / 2) c₃) (min (1 / 1024) (c₁ / (2 * (K + 1)))), by positivity, K, hK, ?_⟩
  intro C hCL n hn X hX s hs α₀ α₁ r₀ hα₀ hα₀c hα₁ hα₁c hr₀ J F hF
  have hS : C.blockRadius = C₀.blockRadius := by unfold Scales.blockRadius; rw [hCL]
  simp only [le_min_iff] at hα₀c hα₁c
  obtain ⟨⟨hα₀₂, hα₀₃⟩, -⟩ := hα₀c
  obtain ⟨⟨hα₁₂, -⟩, hα₁₄, hα₁₁⟩ := hα₁c
  have hKα : K * α₁ < c₁ := by
    rw [le_div_iff₀ (by positivity)] at hα₁₁
    nlinarith
  -- a radius `ρ` and a constant `α₁'` with `K α₁ ≤ K α₁' < ρ`
  obtain ⟨ρ, hρ₁, hρ₂⟩ := exists_between (lt_min hKα (show K * α₁ < r₀ / 8 by linarith))
  obtain ⟨α₁', hα₁', hα₁'₂, hα₁'ρ⟩ : ∃ α₁' > α₁, α₁' ≤ c₂ ∧ K * α₁' < ρ := by
    have h : ∀ᶠ x in 𝓝[>] α₁, x ≤ c₂ ∧ K * x < ρ :=
      nhdsWithin_le_nhds (((eventually_lt_nhds (by linarith)).mono fun _ h ↦ h.le).and
        ((continuous_const.mul continuous_id).continuousAt.eventually_lt_const hρ₁))
    obtain ⟨x, hx, hx'⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨x, hx', hx⟩
  obtain ⟨J', hJ'⟩ := H₁ hF (hρ₂.le.trans (min_le_left _ _))
    (by linarith [hρ₂.trans_le (min_le_right _ _)])
  -- the values at the representatives
  have key : ∀ {Br α₀' : ℝ} {q : PairOn N X} {U : SupportField G X} {A : Form1 N C.size},
      α₀' ≤ c₂ → 0 ≤ α₀' → (∀ p ∈ plaquettesIn X,
        (plaqDev (U.extend 1) p : ℝ) ≤ α₀ * (C.spacing 0 / C.spacing n) ^ 2) →
      IsPairSpaceConfigRep C G Br n α₀' α₁' q U A →
      J' (fun b ↦ C.complexAverage n hn (PairOn.toConfig ⟨q.U, 0⟩) b.1.1 b.1.2) =
        F (fun b ↦ fieldAverage C.toScales hr n hn (U.extend 1) b.1.1 b.1.2)
          (pairAverageExponent hG hn s (U.extend 1) A) := by
    intro Br α₀' q U A h₁ h₀ hU h
    obtain ⟨h₂, h₃, -⟩ := H₂ hCL hX hs h₀ h₁ (hα₁.trans hα₁'.le) hα₁'₂ h
    exact (congrArg J' (funext h₂)).trans (hJ' _ ⟨_, hU, rfl⟩ _ (h₃.trans_lt hα₁'ρ))
  refine ⟨fun u ↦ J' fun b ↦ C.complexAverage n hn (PairOn.toConfig ⟨u, 0⟩) b.1.1 b.1.2, ?_⟩
  intro Br D hBr hD hDJ
  refine ⟨.of_forall_exists fun q hq ↦ ?_, fun q hq U hU ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨U, A₀, h⟩ := hD q hq
    have hU : ∀ p ∈ plaquettesIn X, (plaqDev (U.extend 1) p : ℝ) ≤
      α₀ * (C.spacing 0 / C.spacing n) ^ 2 := fun p hp ↦ h.plaq_le_of_mem hp
    have hα₀' : 0 ≤ α₀ + c₂ / 2 := by positivity
    have hα₀'₂ : α₀ + c₂ / 2 ≤ c₂ := by linarith
    refine h.exists_differentiableOn_eq hBr (α₀' := α₀ + c₂ / 2) (by linarith) hα₁' hα₁₄ (hDJ q hq)
      univ_mem ?_
    refine DifferentiableOn.congr (f := fun AJ ↦ F
      (fun b ↦ fieldAverage C.toScales hr n hn (U.extend 1) b.1.1 b.1.2)
        (pairAverageExponent hG hn s (U.extend 1) AJ.1)) ?_ ?_
    · refine (hF _ ⟨_, hU, rfl⟩).differentiableOn.comp (fun AJ hAJ ↦ ?_) fun AJ hAJ ↦ ?_
      all_goals obtain ⟨q', h'⟩ := hAJ.1
      all_goals obtain ⟨-, h₂, h₃⟩ := H₂ hCL hX hs hα₀' hα₀'₂ (hα₁.trans hα₁'.le) hα₁'₂ h'
      · exact (h₃.comp AJ differentiableAt_fst).differentiableWithinAt
      · refine mem_ball_zero_iff.2 (h₂.trans_lt (hα₁'ρ.trans ?_))
        have := hρ₂.trans_le (min_le_right _ _)
        linarith [(mul_nonneg hK hα₁).trans_lt hρ₁]
    · rintro AJ ⟨⟨q', h'⟩, -⟩
      have e : (PairOn.ofRep (C.spacing 0 : ℂ) U AJ.1 AJ.2).U = q'.U :=
        (congrArg PairOn.U h'.eq_ofRep).symm
      simp only [e]
      exact key hα₀'₂ hα₀' hU h'
  · -- at a gauge field the exponent is `0`
    obtain ⟨_, _, h⟩ := hD q hq
    have hqU : EqOnBondsIn X q.toConfig U.toConfig := fun b hb ↦
      (PairOn.toConfig_of_mem q hb).trans (hU ⟨b, hb⟩)
    have hpl : ∀ p ∈ plaquettesIn X,
        (plaqDev U p : ℝ) ≤ α₀ * (C.spacing 0 / C.spacing n) ^ 2 := fun p hp ↦ by
      rw [coe_plaqDev, ← plaq_congr_of_bondsIn hqU (mem_plaquettesIn.1 hp).2]
      exact h.plaq_pair_le_of_mem hp
    have hF' := hF _ ⟨U, hpl, rfl⟩
    rw [← hF'.apply_zero (by linarith [mul_nonneg hK hα₁]), ← hJ' _ ⟨U, hpl, rfl⟩ 0
      (by simpa using (mul_nonneg hK hα₁).trans_lt hρ₁)]
    refine congrArg J' (funext fun b ↦ ?_)
    have hb := Scales.mem_bondsWithin.1 (hs b.2)
    rw [H₃ hS hα₀ hα₀₃ (.of_forall_mem_plaquettesIn hX hα₀ hpl (hs b.2))]
    refine (Scales.complexAverage_congr
      (hqU.mono (Scales.bondCells_subset _ hn hX hb.1 hb.2))).trans ?_
    ext1
    simp
  · obtain ⟨U, A, h⟩ := hD q hq
    have hU : ∀ p ∈ plaquettesIn X, (plaqDev (U.extend 1) p : ℝ) ≤
      α₀ * (C.spacing 0 / C.spacing n) ^ 2 := fun p hp ↦ h.plaq_le_of_mem hp
    refine ⟨_, ⟨U.extend 1, hU, rfl⟩, _,
      (H₂ hCL hX hs hα₀ (by linarith) hα₁ (by linarith) h).2.1, ?_⟩
    exact key (by linarith) hα₀ hU (h.mono hBr le_rfl hα₁'.le)

end CoreLean.WilsonLoop
