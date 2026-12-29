module

public import CoreLean.WilsonLoop.Core.BoxAverages
public import CoreLean.WilsonLoop.Core.BoxGeneralLandau
public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.CubeSystemMargins
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.NormalisedWeight
public import CoreLean.WilsonLoop.Core.StepInnerOuter
public import CoreLean.WilsonLoop.Core.TwoFreeMinimisers
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Mul

/-!
# The plaquettes of the background of the box — `lem:box-plaquettes`

`lem:box-plaquettes` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), which is
`prop:box-background`(ii): in `X^{∼-1}` the plaquettes of the background `U^r_0` of the box of a
small and old component `X` are at most `2 (1 + κ_s) ε_n` up to a term which decays with the
distance from the box `Λ_X`.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.IsBoxPlaquetteConstants`: the numbers `c₁₀`, `C₁₄` of
  `prop:box-background` for its part (ii), `eq:box-background-plaquettes`.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.TwoMinimisersComparison.exists_isBoxPlaquetteConstants`:
  **`lem:box-plaquettes`**, with the numbers for which `prop:box-general`(i) holds.
* `CoreLean.WilsonLoop.Label.IsSmallOld.cubeSupport_four_subset`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.disjoint_cubeSupport_four_treatedBox`: `□^{∼4}` lies in the
  top domain of the minimal sequence of `X` and does not meet `Λ_X`.

## Implementation notes

* **`lem:two-minimisers`(ii)** enters as the hypothesis `TwoMinimisersComparison`, which holds
  beyond thresholds of the numbers (`MinimiserConstants.eventually_exists_twoMinimisersComparison`).
* **The numbers.**  `c₁₀` is made smaller and `C₁₄` larger, which keeps the part (i)
  (`IsBoxGeneralConstants.mono`) and the part (ii) (`IsBoxPlaquetteConstants.mono`).
* **The condition** `10 C_c C_s a_⋆ e^{-δ₂ M₂ R_n} ≤ ε_n` has the form of
  `AdmissibleConstants.exists_box_background_conditions`. The number `c₁₀` depends on `a_⋆`; the
  number `C₁₄` does not, so that `a_⋆` may be chosen after it.

## References

* Core, `prop:box-background`(ii), `lem:box-plaquettes`, `eq:box-background-plaquettes`,
  `lem:reduced-regions`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The cubes of the tests near a small and old component -/

/-- The points of `□^{∼4}` are within `(L + 4) M₂ R_n a_n` of each point `z` of the cube `□`. -/
theorem CubeSystem.dinf_le_of_mem_cubeSupport_four {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k}
    {z y : Site C.size} (hy : y ∈ cubeSupport C n hn ((C.s n hn).cubeOf z) 4) :
    Blocks.dinf y z ≤ (C.L + 4) * (C.M₂ * C.R n * C.L ^ n) := by
  rw [CubeSystem.mem_cubeSupport_iff] at hy
  have h₁ := (C.s n hn).dinf_centre_cubeOf_le z
  have h₂ := Blocks.dinf_triangle y ((C.s n hn).centre ((C.s n hn).cubeOf z)) z
  rw [Blocks.dinf_comm z] at h₁
  rw [CubeSystem.m_side] at hy
  have h₃ : (C.s n hn).side = C.L * (C.M₂ * C.R n * C.L ^ n) := by rw [CubeSystem.s_side]; ring
  rw [h₃] at h₁ hy
  rw [add_mul]
  omega

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)

include hX

/-- **`□^{∼4}` lies in the top domain of the minimal sequence of `X`** (Core, the proof of
`lem:box-plaquettes`, "`W = □^{∼4}` lies in `Ω_n(X)`"), for the cube `□` of `𝗌_n` of a point of
`X^{∼-1}`, the operation being that of `𝗋_n`: `□^{∼4}` is within `(L + 4) M₂ R_n a_n` of the point,
the depth of the top domain is at most `20 M_c a_n ≤ M₂ R_n a_n`, and `(L + 5) M₂ ≤ L² M₂ ≤ M`. -/
theorem cubeSupport_four_subset {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} (hM₁ : M₁ ≤ C.L ^ eMc)
    (hM₂ : eMc ≤ C.eM₂) (hR : 20 ≤ C.R n) {z : Site C.size}
    (hz : z ∈ ℓ.componentInterior X) :
    cubeSupport C n ℓ.ord_le ((C.s n ℓ.ord_le).cubeOf z) 4 ⊆
      (C.pi n ℓ.ord_le).unionSites X ∩
        (minimalSeq C.toScales eMc M₁ ((C.pi n ℓ.ord_le).unionSites X) heMc n ℓ.ord_le).Ω n := by
  have hX' : (C.r n ℓ.ord_le).unionSites ((C.r n ℓ.ord_le).inner ((C.pi n ℓ.ord_le).unionSites X)) =
      (C.pi n ℓ.ord_le).unionSites X := hX.isUnion_r.unionSites_inner
  have hd := (C.r n ℓ.ord_le).distGE_unionSites_shrink
    ((C.r n ℓ.ord_le).inner ((C.pi n ℓ.ord_le).unionSites X)) 1
  rw [hX', one_mul, CubeSystem.r_side] at hd
  set m := C.M₂ * C.R n * C.L ^ n with hm
  -- `(L + 5) M₂ ≤ L² M₂ ≤ M`
  have hr : (C.L + 5) * m ≤ C.M * C.R n * C.L ^ n := by
    have h3 := C.three_le_L
    have h₁ := C.L_sq_mul_M₂_le_M
    calc (C.L + 5) * m ≤ C.L ^ 2 * m := Nat.mul_le_mul_right _ (by nlinarith)
      _ = C.L ^ 2 * C.M₂ * C.R n * C.L ^ n := by rw [hm]; ring
      _ ≤ _ := by gcongr
  have hdepth : minimalDepth C.toScales eMc M₁ n ≤ m := by
    refine (minimalDepth_le_twenty_mul hM₁ n).trans (Nat.mul_le_mul_right _ ?_)
    rw [mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right C.L_pos hM₂) hR
  have hfar {y w : Site C.size}
      (hy : y ∈ cubeSupport C n ℓ.ord_le ((C.s n ℓ.ord_le).cubeOf z) 4)
      (hw : w ∈ ((C.pi n ℓ.ord_le).unionSites X)ᶜ) : m + 1 ≤ Blocks.dinf w y := by
    have h₁ := hd z hz w hw
    have h₂ := CubeSystem.dinf_le_of_mem_cubeSupport_four hy
    have h₃ := Blocks.dinf_triangle z y w
    rw [Blocks.dinf_comm z y, Blocks.dinf_comm y w] at h₃
    have h₄ : (C.L + 5) * m = (C.L + 4) * m + m := by ring
    have h₅ : 0 < m := Nat.mul_pos (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
      (pow_pos C.L_pos _)
    rw [← hm] at h₂
    omega
  refine subset_inter (fun y hy ↦ by_contra fun h ↦ ?_)
    (subset_minimalSeq_Ω_of_distGE le_rfl fun w hw y hy ↦ ?_)
  · have := hfar hy (mem_compl.2 h)
    rw [Blocks.dinf_self] at this
    omega
  · have := hfar hy hw
    omega

/-- **`□^{∼4}` does not meet `Λ_X`** (Core, the proof of `lem:box-plaquettes`), for the cube `□` of
`𝗌_n` of a point of `Ω_n`: eight cubes of `𝗋_n` separate `Λ_X ⊂ W_{n-1}` from `Ω_n`. -/
theorem disjoint_cubeSupport_four_treatedBox {z : Site C.size}
    (hz : z ∈ ℓ.Ω n) :
    Disjoint (cubeSupport C n ℓ.ord_le ((C.s n ℓ.ord_le).cubeOf z) 4) (ℓ.treatedBox P X) := by
  refine disjoint_left.2 fun y hy hyΛ ↦ ?_
  have hd := distGE_oldNbhd (ℓ := ℓ) (X := X) (j := n - 1) (by have := hX.one_le; omega) 0 8 y
    (hX.treatedBox_subset_oldNbhd hyΛ) z (mem_compl.2 fun h ↦ ?_)
  · rw [Nat.sub_add_cancel hX.one_le] at hd
    have h₂ := CubeSystem.dinf_le_of_mem_cubeSupport_four hy
    have h₁ := C.L_sq_mul_M₂_le_M
    have h3 := C.three_le_L
    have h₃ : (C.L + 4) * (C.M₂ * C.R n * C.L ^ n) ≤ C.M * C.R n * C.L ^ n := by
      calc (C.L + 4) * (C.M₂ * C.R n * C.L ^ n) ≤ C.L ^ 2 * (C.M₂ * C.R n * C.L ^ n) :=
            Nat.mul_le_mul_right _ (by nlinarith)
        _ = C.L ^ 2 * C.M₂ * C.R n * C.L ^ n := by ring
        _ ≤ _ := by gcongr
    have h₅ : 0 < C.M * C.R n * C.L ^ n := Nat.mul_pos
      (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)) (pow_pos C.L_pos _)
    omega
  · rw [zero_add, ← hX.unionSites_sdiff_Ω_eq_oldNbhd] at h
    exact (mem_sdiff.1 h).2 hz

end Label.IsSmallOld

namespace MinimiserConstants

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
  (hr : G.IsLogRadius r) (hG : G.LieInput)

/-- **The numbers `c₁₀`, `C₁₄` of `prop:box-background` for its part (ii)** (Core), at the numbers
`K` of `thm:minimiser` and `Q` of `lem:two-minimisers`, the block size `M_c = L^{eMc}` of the
minimal sequences, a number `a_⋆` and the number `c₉` of `prop:free-data`: under the hypotheses of
the proposition (`box_background`: `X` small and old, `κ_s ≤ ¼`, `eq:box-smallness`, and `χ_{n,Λ}`
and the test function `χ_n` on the cubes of `X ∩ Ω_n^{∼4}` not zero at `V`) and
`10 C_c C_s a_⋆ e^{-δ₂ M₂ R_n} ≤ ε_n`, for every isometry `r` (a signed permutation of the
coordinates) and every plaquette `p` of `T^{(0)}` in `X^{∼-1}`, with the operation of `𝗋_n`,
`eq:box-background-plaquettes`:

`(a_n/a_0)² |U^r_0(∂p) - 1| ≤ (2 (1 + κ_s) + C₁₄ M⁶ e^{-½ δ₂ dist(p, Λ_X)/a_n}) ε_n`.

The `10` is the number `C_p` of `lem:two-minimisers`(ii) in `TwoMinimisersComparison`; the
transports of the axial gauge are the rules `ax` or `m`; `7 ≤ R_n` is the Core's `R_n ≥ L`, as `R_n`
is a power of `L`; the distance is the least `ℓ^∞`-distance `plaqInfDinf` of a corner of `p` from a
site of `Λ_X`, which is nonempty by `Label.IsSmallOld.treatedBox_nonempty`. -/
structure IsBoxPlaquetteConstants (Q : LocalisedBackgroundConstants) (eMc : ℕ)
    (aStar c₉ c₁₀ C₁₄ : ℝ) : Prop where
  /-- The smallness threshold of `prop:box-background` is positive. -/
  pos : 0 < c₁₀
  /-- The plaquette estimate `eq:box-background-plaquettes` on `X^{∼-1}`. -/
  property : ∀ (C : CubeSystem), C.L = L → ∀ (heMc : eMc ≤ C.mT), eMc ≤ C.eM₂ →
    ∀ (t : RetainedGauge.TransportRule) (n : ℕ) (ℓ : Label C n) (O : OperationParams)
      (X : Finset (C.pi n ℓ.ord_le).Idx), ℓ.IsSmallOld O X →
      ∀ κ : ℝ, 0 < κ → κ ≤ 1 / 4 → 7 ≤ C.R n → ∀ ε : ℝ, 0 < ε →
      (C.M : ℝ) ^ 16 * ε ≤ c₁₀ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c₁₀ →
      10 * Q.Cc * Q.Cs * aStar * Real.exp (-(Q.δ₂ * C.M₂ * C.R n)) ≤ ε →
      ∀ V : GField G (C.cellNum n),
      (K.cubeTestParams hr hG C eMc heMc).boxTestFactor
        (TransportRule.ofRetained C.toScales hr hG t) n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox O X) κ ε ((C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n) V ≠ 0 →
      (K.cubeTestParams hr hG C eMc heMc).testProduct n ℓ.ord_le κ (ENNReal.ofReal ε)
        ((C.pi n ℓ.ord_le).unionSites X ∩ (C.r n ℓ.ord_le).unionSites
          (Cubes.enlargeIter 4 ((C.r n ℓ.ord_le).inner (ℓ.Ω n)))) V ≠ 0 →
      ∀ (σ : Equiv.Perm (Fin 4)) (η : Fin 4 → Bool) (x : Site C.size) (μ ν : Fin 4),
      plaqCorners x μ ν ⊆ ℓ.componentInterior X →
      ((C.L : ℝ) ^ n) ^ 2 * plaqDev (((K.cubeTestParams hr hG C eMc heMc).boxMinimiser
          (TransportRule.ofRetained C.toScales hr hG t) n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
          (ℓ.treatedBox O X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (LatticeSymm.signedPerm σ η) V).extend 1)
          (x, μ, ν) ≤
        (2 * (1 + κ) + C₁₄ * (C.M : ℝ) ^ 6 * Real.exp (-(Q.δ₂ / 2 *
          ((plaqInfDinf (x, μ, ν) (ℓ.treatedBox O X)).toNat / (C.L : ℝ) ^ n)))) * ε

variable {K hr hG}

/-- The numbers of part (ii) remain such for a smaller positive `c₁₀` and a larger `C₁₄`. -/
theorem IsBoxPlaquetteConstants.mono {Q : LocalisedBackgroundConstants} {eMc : ℕ}
    {aStar c₉ c₁₀ c₁₀' C₁₄ C₁₄' : ℝ} (h : K.IsBoxPlaquetteConstants hr hG Q eMc aStar c₉ c₁₀ C₁₄)
    (hc₀ : 0 < c₁₀') (hc : c₁₀' ≤ c₁₀) (hC : C₁₄ ≤ C₁₄') :
    K.IsBoxPlaquetteConstants hr hG Q eMc aStar c₉ c₁₀' C₁₄' := by
  refine ⟨hc₀, ?_⟩
  intro C hL heMc hM₂ t n ℓ O X hX κ hκ hκ' hR ε hε h16 h5 hexp V hbox htest σ η x μ ν hx
  refine (h.property C hL heMc hM₂ t n ℓ O X hX κ hκ hκ' hR ε hε (h16.trans hc) (h5.trans hc)
    hexp V hbox htest σ η x μ ν hx).trans ?_
  gcongr

/-- **`prop:box-background`(ii), `lem:box-plaquettes`** (Core): the plaquettes of the background of
the box. Let `K` be numbers of `thm:minimiser` at which its conclusion holds, `Q` numbers of
`lem:two-minimisers`(ii), which enters as the hypothesis `TwoMinimisersComparison`, `c₉`, `B₈`
numbers of `prop:free-data` and `c₁₀`, `C₁₄` numbers of `prop:box-general`(i) for them. Then there
is a larger `C₁₄'`, and for every `a_⋆ > 0` a smaller `c₁₀' > 0`, with which both
`prop:box-general`(i) and `eq:box-background-plaquettes` hold. The Core assumes `L ≥ 49` from
`sec:cluster-expansion` on.

The Core's proof. Off `Ω_n` the comparison is that of `U^r_0` with `U_{n,X}(V^e)` on `X`, whose
fields differ on the bonds with an end in `Λ_X`
(`TwoMinimisersComparison.plaqDev_freeMinimiser_le_of_mem_freeCriticalSet`), and gives
`C₁₄' = max {C₁₄, 200 e^{δ₂} C_c B₈}`. A plaquette with a corner in `Ω_n` lies in `□^∼` for a cube
`□` of the test function, and the comparison is with the minimiser of the cube
(`TwoMinimisersComparison.plaqDev_freeMinimiser_le_of_cube`); by `cor:axial-straight` the data on
the lower layers deviate by at most a constant times `α = 5 B₃ B₈ M⁶ ε_n`, which is small by the
choice of `c₁₀'`. -/
theorem TwoMinimisersComparison.exists_isBoxPlaquetteConstants {eMc : ℕ}
    {Kd : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants}
    (h : K.TwoMinimisersComparison hr hG eMc Kd Q) (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG)
    (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) {c₉ B₈ c₁₀ C₁₄ : ℝ}
    (hf : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ C₁₄' : ℝ, C₁₄ ≤ C₁₄' ∧ ∀ aStar : ℝ, 0 < aStar → ∃ c₁₀' : ℝ, c₁₀' ≤ c₁₀ ∧
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀' C₁₄' ∧
      K.IsBoxPlaquetteConstants hr hG Q eMc aStar c₉ c₁₀' C₁₄' := by
  obtain ⟨Ca, hCa, ca, hca, Hax⟩ :=
    exists_bondDeviation_fieldAverage_freeMinimiser_le hr hG
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hf.one_le
  have hB₃ : 0 < K.B₃ := zero_lt_one.trans_le K.one_le_B₃
  refine ⟨max C₁₄ (200 * Q.Cc * B₈ * Real.exp Q.δ₂), le_max_left _ _, fun aStar ha ↦ ?_⟩
  -- the numbers
  obtain ⟨c, hc, hc₁₀, hc₉, hεs, hcp, hαc, hβr, hsm, hβr', hsm', hαa⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₁₀ ∧
      5 * B₈ * c ≤ c₉ ∧ 5 * c ≤ K.εStar Kd eMc ∧ 5 / 2 * c ≤ twoMinimisersThreshold N ∧
      5 * K.B₃ * B₈ * c ≤ ca ∧ Ca * (5 * K.B₃ * B₈ * c) ≤ r ∧
      4 * (Ca * (5 * K.B₃ * B₈ * c)) ≤ 8 * Q.Cs * K.B₃ * Q.aCirc ∧ 5 * B₈ * c ≤ r ∧
      4 * (5 * B₈ * c) ≤ 8 * Q.Cs * K.B₃ * Q.aCirc ∧
      4 * (Ca * (5 * K.B₃ * B₈ * c)) ≤ Q.Cs * aStar := by
    have hroom : 0 < 8 * Q.Cs * K.B₃ * Q.aCirc := by
      have := Q.Cs_pos; have := Q.aCirc_pos; positivity
    obtain ⟨c, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ :=
      ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and <|
        (eventually_const_mul_le_nhdsGT_zero 1 hb.pos).and <|
        (eventually_const_mul_le_nhdsGT_zero (5 * B₈) hf.pos).and <|
        (eventually_const_mul_le_nhdsGT_zero 5 (K.εStar_pos Kd eMc)).and <|
        (eventually_const_mul_le_nhdsGT_zero (5 / 2) (twoMinimisersThreshold_pos (N := N))).and <|
        (eventually_const_mul_le_nhdsGT_zero (5 * K.B₃ * B₈) hca).and <|
        (eventually_const_mul_le_nhdsGT_zero (Ca * (5 * K.B₃ * B₈)) hr.pos).and <|
        (eventually_const_mul_le_nhdsGT_zero (4 * (Ca * (5 * K.B₃ * B₈))) hroom).and <|
        (eventually_const_mul_le_nhdsGT_zero (5 * B₈) hr.pos).and <|
        (eventually_const_mul_le_nhdsGT_zero (4 * (5 * B₈)) hroom).and
        (eventually_const_mul_le_nhdsGT_zero (4 * (Ca * (5 * K.B₃ * B₈)))
          (mul_pos Q.Cs_pos ha))).exists
    exact ⟨c, h₀, by linarith, h₂, h₃, h₄, h₅, by linarith, by linarith, h₈, by linarith,
      by linarith⟩
  refine ⟨c, hc₁₀, hb.mono hc hc₁₀ (le_max_left _ _), hc, ?_⟩
  intro C hL heMc hM₂ t n ℓ O X hX κ hκ hκ' hR ε hε h16 h5 hexp V hbox htest σ η x μ ν hx
  set P := K.cubeTestParams hr hG C eMc heMc
  set 𝔱 := TransportRule.ofRetained C.toScales hr hG t
  set XZ := (C.pi n ℓ.ord_le).unionSites X
  obtain ⟨⟨Ve, he, hVe, hdefe, hte⟩, hprop⟩ := box_background hr hG K eMc hMc hb C hL heMc hM₂ 𝔱 n
    ℓ O X hX κ hκ hκ' hR ε hε (h16.trans hc₁₀) (h5.trans hc₁₀) V hbox htest
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have h6 : (C.M : ℝ) ^ 6 * ε ≤ c :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le).trans h16
  have hεc : ε ≤ c := (le_mul_of_one_le_left hε.le (one_le_pow₀ hM)).trans h16
  have hBc := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 5 * B₈)
  have FD := hf.property C hL heMc hM₂ 𝔱 n ℓ.ord_le hX.one_le XZ _ hX.isFreeDataRegion V Ve (5 * ε)
    he hVe (by have := mul_le_mul_of_nonneg_left h16 (by positivity : 0 ≤ 5 * B₈); linarith)
    (by have := mul_le_mul_of_nonneg_right hf.one_le hc.le; linarith)
  have hxX : plaqCorners x μ ν ⊆ XZ := hx.trans ((C.r n ℓ.ord_le).shrinkSites_subset _ _)
  have hmem := hprop.mem_criticalSet σ η
  have hMc' : K.R₂ * K.M₁ ≤ C.L ^ eMc := hL ▸ hMc
  have hM₁ : K.M₁ ≤ C.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hMc'
  have hRL : 21 ≤ C.R n := by
    refine (by omega : 21 ≤ C.L).trans (Nat.le_self_pow (fun h0 ↦ ?_) _)
    rw [CubeSystem.R, h0, pow_zero] at hR
    omega
  have hZ := (C.pi n ℓ.ord_le).isUnion_unionSites X
  by_cases hΩ : Disjoint (plaqCorners x μ ν) (ℓ.Ω n)
  · have hxΩ : plaqCorners x μ ν ⊆ XZ \ ℓ.Ω n := subset_sdiff.2 ⟨hxX, hΩ⟩
    have hsub := hX.sdiff_Ω_subset_minimalSeq_Ω (heMc := heMc) hM₁ hM₂ (by omega)
    have hΛΩ : ℓ.treatedBox O X ⊆ (P.freeSeq n ℓ.ord_le XZ).Ω n := by
      refine (hX.treatedBox_subset_oldNbhd.trans (Label.oldNbhd_mono (Nat.zero_le 8))).trans ?_
      rw [← hX.unionSites_sdiff_Ω_eq_oldNbhd]
      exact hsub
    have hUe : ((C.L : ℝ) ^ n) ^ 2 * plaqDev ((P.freeMinimiser 𝔱 n ℓ.ord_le XZ Ve).extend 1)
        (x, μ, ν) ≤ 2 * (1 + κ) * ε :=
      C.pow_sq_mul_plaqDev_le_of_plaqTestValue_le sdiff_subset (by positivity) hte 1 hxΩ
    have key := h.plaqDev_freeMinimiser_le_of_mem_freeCriticalSet hK hL hMc' hM₂ hZ
      (hX.isUnion_treatedBox.of_dvd (C.cells_side_dvd_pi ℓ.ord_le)) hΛΩ hB₈.le FD hdefe
      (by positivity) hVe ((mul_le_mul_of_nonneg_left hεc (by norm_num)).trans hεs) he
      (by linarith) (by linarith) hmem (d := (plaqInfDinf (x, μ, ν) (ℓ.treatedBox O X)).toNat)
      (subset_inter hxX (hxΩ.trans hsub)) (hUe.trans (by nlinarith)) fun z hz y hy ↦ by
        exact_mod_cast ENat.toNat_le_of_le_natCast (plaqInfDinf_le (p := (x, μ, ν)) hz hy)
    set D := ((plaqInfDinf (x, μ, ν) (ℓ.treatedBox O X)).toNat : ℝ) / (C.L : ℝ) ^ n
    refine key.trans ((add_le_add_left hUe _).trans ?_)
    have he : Real.exp (-(Q.δ₂ / 2 * (D - 2))) = Real.exp Q.δ₂ * Real.exp (-(Q.δ₂ / 2 * D)) := by
      rw [← Real.exp_add]
      ring_nf
    have hC := mul_le_mul_of_nonneg_right (le_max_right C₁₄ (200 * Q.Cc * B₈ * Real.exp Q.δ₂))
      (by positivity : 0 ≤ (C.M : ℝ) ^ 6 * Real.exp (-(Q.δ₂ / 2 * D)) * ε)
    rw [he]
    linarith
  · obtain ⟨z, hz, hzΩ⟩ := not_disjoint_iff.1 hΩ
    set c' := (C.s n ℓ.ord_le).cubeOf z
    have hcW := hX.cubeSupport_four_subset (heMc := heMc) hM₁ hM₂ (by omega) (hx hz)
    have hcΛ := hX.disjoint_cubeSupport_four_treatedBox hzΩ
    have hx1 : plaqCorners x μ ν ⊆ cubeSupport C n ℓ.ord_le c' 1 := by
      have hdx {w : Site C.size} (hw : w ∈ plaqCorners x μ ν) : Blocks.dinf x w ≤ 2 := by
        have h₁ := dinf_self_add_unit x μ
        have h₂ := dinf_self_add_unit x ν
        have h₃ := dinf_self_add_unit (x + unit _ μ) ν
        have h₄ := Blocks.dinf_triangle x (x + unit _ μ) (x + unit _ μ + unit _ ν)
        simp only [plaqCorners, mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · simp
        all_goals omega
      intro w hw
      rw [CubeSystem.mem_cubeSupport_iff, one_mul]
      have h₁ : Blocks.dinf z ((C.s n ℓ.ord_le).centre c') ≤ _ :=
        (C.s n ℓ.ord_le).dinf_centre_cubeOf_le z
      have h₂ := Blocks.dinf_triangle w z ((C.s n ℓ.ord_le).centre c')
      have h₃ := Blocks.dinf_triangle w x z
      rw [Blocks.dinf_comm w x] at h₃
      have h₄ : 21 ≤ (C.m n ℓ.ord_le).side := by
        rw [CubeSystem.m_side]
        exact hRL.trans ((Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)).trans
          (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))
      have := hdx hw
      have := hdx hz
      omega
    have hdefr := FD.isFreeDefined _ hmem.1
    have hoff {W' : GField G (C.cellNum n)}
        (hW' : W' ∈ GField.extensions (C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox O X)) V) :
        EqOnBondsIn (n := C.cellNum n)
          ((C.cells n ℓ.ord_le).pointsIn (cubeSupport C n ℓ.ord_le c' 4)) W' V := by
      refine fun b hb ↦ hW' b ?_
      obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
      rw [Scales.mem_bondsMeeting, not_or]
      exact ⟨disjoint_left.1 hcΛ (CubeGrid.mem_pointsIn.1 h₁),
        disjoint_left.1 hcΛ (CubeGrid.mem_pointsIn.1 h₂)⟩
    have htc := CubeTestParams.test_lt_of_testProduct_ne_zero hκ (by positivity)
      ENNReal.ofReal_ne_top htest (hX.cubeOf_mem_inner_inter_Ω 4 (mem_inter.2 ⟨hxX hz, hzΩ⟩))
    rw [← ofReal_softThreshold hκ.le ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at htc
    set α := 5 * K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε with hα
    have hα₀ : 0 ≤ α := by positivity
    have hαc' : α ≤ 5 * K.B₃ * B₈ * c := by
      rw [hα, mul_assoc]
      exact mul_le_mul_of_nonneg_left h6 (by positivity)
    have hCα := mul_le_mul_of_nonneg_left hαc' (zero_le_one.trans hCa)
    have key := h.plaqDev_freeMinimiser_le_of_cube hK hL hMc' hM₂ hZ hRL hcW hdefr
      (hoff hmem.1.1) (ε := 5 * ε) (by positivity) (V := V)
      ((Scales.plaqSmallOn_congr (hoff he)).1 fun p hp ↦ hVe p (plaquettesIn_mono
        (CubeGrid.pointsIn_mono (hcW.trans inter_subset_left)) hp))
      ((mul_le_mul_of_nonneg_left hεc (by norm_num)).trans hεs) (a := (1 + κ) * ε)
      (by positivity) htc.le (by nlinarith) (β := Ca * α) (by positivity)
      (fun i hi hin b hb ↦ ?_) (by linarith) (by linarith) hx1
    · refine key.trans ?_
      have hCc := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) Q.Cc_nonneg)
        (Real.exp_pos (-(Q.δ₂ * (C.M₂ * C.R n)))).le
      have h₁ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hCα zero_le_four).trans hαa)
        hCc
      have h₂ : 0 ≤ max C₁₄ (200 * Q.Cc * B₈ * Real.exp Q.δ₂) * (C.M : ℝ) ^ 6 *
          Real.exp (-(Q.δ₂ / 2 *
            ((plaqInfDinf (x, μ, ν) (ℓ.treatedBox O X)).toNat / (C.L : ℝ) ^ n))) * ε := by
        have : 0 ≤ max C₁₄ (200 * Q.Cc * B₈ * Real.exp Q.δ₂) :=
          (mul_nonneg (by have := Q.Cc_nonneg; positivity) (Real.exp_pos _).le).trans
            (le_max_right _ _)
        positivity
      rw [mul_assoc Q.δ₂] at hexp
      linarith [mul_pos hκ hε]
    · rw [bondDeviation_comm]
      exact Hax L K C eMc heMc t n ℓ.ord_le XZ _ hdefr α hα₀ (hαc'.trans hαc)
        (hprop.mem_regularFields σ η) i hi hin.le b (Scales.mem_bondsWithin.2
          ((Scales.mem_bondsWithin.1 hb).imp (hcW ·) (hcW ·)))

end MinimiserConstants

end CoreLean.WilsonLoop
