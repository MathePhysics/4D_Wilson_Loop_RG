module

public import CoreLean.DD1a
public import CoreLean.FBoxBound
public import CoreLean.RetainedLandauGaugeData
public import CoreLean.WilsonLoop.Core.SeqDomBridge
public import CoreLean.WilsonLoop.Lattice.ConfigCast

/-!
# The action of a weight at a field bounded in the units of the layers

The proof of Core `lem:remainder-local`, "The action as a sum over the cubes" and "The parameters":
on a plaquette of the layer `j` the field and its covariant first differences are used in the
units `a_j`; the change of the action of the plaquette is Lipschitz in these norms with the
constant `C(a₀/a_j)⁴`, and a field with the decay `eq:step-field-block` costs at most
`C(a₀/a_n)⁴` per site.  This file states that bound for any weight `ζ` with values in `[0, 1]`,
with the number of sites of its support, and supplies its hypothesis on the configuration from
the regularity of a real background.

## Main statements

* `CoreLean.WalkFamilies.phiBox_sub_le_card_mul_of_yNorm`: `|Φ_ζ(𝐀₀ + Δ) - Φ_ζ(𝐀₀)|` is at most
  the number of sites of the support of `ζ` times `252(√Nα + 10ρ)(η₀/5)L¹²/L^{4n}`, for an
  increment with the bounds `eq:step-field-block`, `ωL⁸ ≤ 1`.  Upstream's `fBox_bound` is the
  case of the weight `ζ_□` of a cube of the step, whose support has at most `(2L^{m_M+n})⁴` sites
  (`card_stepZeta_support`).
* `CoreLean.RetainedGauge.RegularField.norm_Ad_le_and_hs_plaq_sub_one_le`: a regular field of a
  sequence has at every site the transports and the plaquettes asked by that bound, the
  plaquettes in the unit `max(a₀, a_{j(x)}/L)` of the plaquette (Core `def:regular-field`).
* `CoreLean.WalkFamilies.norm_phiBox_le_card_mul_of_regularField`: the two together, at the
  field `0` and a regular background.
* `CoreLean.DirectAction.phiBox_cast`: the action of a weight along an equality of the sizes.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `lem:remainder-local`,
  `lem:step-field`(i), `def:regular-field`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace DirectAction

variable {N : ℕ}

/-- **The action of a weight along an equality of the sizes of the lattices.** -/
theorem phiBox_cast {n n' : ℕ} [NeZero n] [NeZero n'] (h : n = n') (ζ : Site n' → ℝ)
    (U : Config N n') (η : ℝ) (A : Form1 N n) :
    phiBox ζ U η (Form1.cast h A) =
      phiBox (fun x ↦ ζ (x.cast h)) (U.cast h.symm) η A := by
  subst h
  rfl

/-- **The action of a weight does not change at the field zero.** -/
@[simp]
theorem phiBox_zero {n : ℕ} [NeZero n] (ζ : Site n → ℝ) (U : Config N n) (η : ℝ) :
    phiBox ζ U η 0 = 0 := by
  rw [phiBox, RetainedSmallField.expMul_zero', sub_self]

end DirectAction

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
  Transports SFBounds MovedPlaquette

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- **The unit of a plaquette is the spacing of the layer below that of its first corner**:
`max(a₀, a_{j(x)}/L) = a_{max(j(x) - 1, 0)}`. -/
theorem plaqUnit_eq_sp (x : Fine) : plaqUnit (S := S) x = sp S.L S.k (S.toDomSeq.sc x - 1) := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha := a0_pos S
  unfold plaqUnit vectorBlockSpacing
  rcases Nat.eq_zero_or_pos (S.toDomSeq.sc x) with h | h
  · rw [h, pow_zero, mul_one, Nat.zero_sub, sp, pow_zero, one_mul]
    exact max_eq_left (div_le_self ha.le hL)
  · obtain ⟨m, hm⟩ : ∃ m, S.toDomSeq.sc x = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    have e : a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x / S.L = (S.L : ℝ) ^ m * eta S.L S.k := by
      rw [hm, pow_succ]
      field_simp
    rw [e, hm, Nat.add_sub_cancel, sp]
    exact max_eq_right (le_mul_of_one_le_left ha.le (one_le_pow₀ hL))

/-- **A sequence without a domain of the order `n + 1` has its scales at most `n`** (Core
`def:step-setting`, the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n`). -/
theorem _root_.CoreLean.Lattices.SeqDom.sc_toDomSeq_le_of_Ω_succ_eq_empty {n : ℕ}
    (h : S.Ω (n + 1) = ∅) (x : Fine) :
    S.toDomSeq.sc x ≤ n := by
  by_contra! hx
  have hmem := (S.mem_toDomSeq_Ω).1 ((S.toDomSeq.mem_iff x (n + 1)).2 hx)
  rw [h] at hmem
  exact hmem

/-- **The block norm of the form zero is zero.** -/
@[simp]
theorem yNorm_zero (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (y : Bp S) :
    yNorm U β (0 : Forms) y = 0 := by
  refine le_antisymm ?_ (yNorm_nonneg U β 0 y)
  have hD : ∀ (μ : Fin 4) (x : Fine),
      Dfw (PairConcrete.aC S) U μ (0 : Form0 N (SequenceAverages.N0 S)) x = 0 := by
    intro μ x
    simp [Dfw, Ad]
  have h1 : sSup {t | ∃ (i : Fin 4) (x : Fine),
      x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧ t = ‖(0 : Forms) i x‖} ≤ 0 :=
    Real.sSup_nonpos (by rintro t ⟨i, x, -, rfl⟩; simp)
  have h2 : sSup {t | ∃ (i : Fin 4 × Fin 4) (x : Fine),
      x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 ∧
        t = ‖Dfw (PairConcrete.aC S) U i.1 ((0 : Forms) i.2) x‖} ≤ 0 :=
    Real.sSup_nonpos (by rintro t ⟨i, x, -, rfl⟩; simp [hD])
  have h3 : yMod U β (0 : Forms) y ≤ 0 :=
    Real.sSup_nonpos (by rintro t ⟨i, x, x', p, -, -, -, -, -, rfl⟩; simp [hD, Ad])
  have hv := vectorBlockSpacing_pos S y.1
  unfold yNorm
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hv.le h1,
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (vectorBlockSpacing S y.1)) h2,
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (vectorBlockSpacing S y.1)) h3]

/-- The per-site weight of the Lipschitz bound: at a site of a scale `j ≤ n`, the increment
`d = (η₀/5) ω^{(n - j - 2)₊}` costs `ζ(x)·252 K d (a₀/a(x))⁴ ≤ 252 K (η₀/5) L¹²/L^{4n}`. -/
private theorem zeta_mul_site_le {n : ℕ} {x : Fine} (hx : S.toDomSeq.sc x ≤ n) {ζx K η₀ ω : ℝ}
    (hζ : 0 ≤ ζx ∧ ζx ≤ 1) (hK : 0 ≤ K) (hη₀ : 0 < η₀) (hω : 0 < ω)
    (hωL : ω * (S.L : ℝ) ^ 8 ≤ 1) :
    ζx * (6 * (42 * (η₀ / 5 * ω ^ (n - S.toDomSeq.sc x - 2)) * K *
      (a0 S / plaqUnit (S := S) x) ^ 4)) ≤
      252 * K * (η₀ / 5) * (S.L : ℝ) ^ 12 / (S.L : ℝ) ^ (4 * n) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  set j := S.toDomSeq.sc x
  -- `(a₀/a(x))⁴ ≤ L⁴/L^{4j}`
  have hunit : a0 S / plaqUnit (S := S) x ≤ (S.L : ℝ) / (S.L : ℝ) ^ j := by
    have h1 : vectorBlockSpacing S x / S.L ≤ plaqUnit (S := S) x := le_max_right _ _
    have h2 : vectorBlockSpacing S x / S.L = a0 S * ((S.L : ℝ) ^ j / S.L) := by
      unfold vectorBlockSpacing; ring
    have hpos : 0 < a0 S * ((S.L : ℝ) ^ j / S.L) := by have := a0_pos S; positivity
    rw [h2] at h1
    rw [div_le_div_iff₀ (lt_of_lt_of_le hpos h1) (by positivity)]
    calc a0 S * (S.L : ℝ) ^ j = (a0 S * ((S.L : ℝ) ^ j / S.L)) * S.L := by field_simp
      _ ≤ plaqUnit (S := S) x * S.L := by gcongr
      _ = S.L * plaqUnit (S := S) x := by ring
  have hu0 : 0 ≤ a0 S / plaqUnit (S := S) x :=
    div_nonneg (a0_pos S).le (le_trans (a0_pos S).le (le_max_left _ _))
  have hu4 := pow_le_pow_left₀ hu0 hunit 4
  have hw := site_weight hL1 hω.le hωL j n hx
  -- `d (a₀/a(x))⁴ ≤ (η₀/5) L¹²/L^{4n}`
  have hLn : (S.L : ℝ) ^ (4 * n) = (S.L : ℝ) ^ (4 * (n - j)) * ((S.L : ℝ) ^ j) ^ 4 := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := by positivity
  have hdx : η₀ / 5 * ω ^ (n - j - 2) * ((S.L : ℝ) / (S.L : ℝ) ^ j) ^ 4 ≤
      η₀ / 5 * (S.L : ℝ) ^ 12 / (S.L : ℝ) ^ (4 * n) := by
    rw [div_pow, hLn, le_div_iff₀ (by positivity)]
    have e : η₀ / 5 * ω ^ (n - j - 2) * ((S.L : ℝ) ^ 4 / ((S.L : ℝ) ^ j) ^ 4) *
        ((S.L : ℝ) ^ (4 * (n - j)) * ((S.L : ℝ) ^ j) ^ 4) =
        η₀ / 5 * (S.L : ℝ) ^ 4 * (ω ^ (n - j - 2) * (S.L : ℝ) ^ (4 * (n - j))) := by
      field_simp
    rw [e, show (S.L : ℝ) ^ 12 = (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ 8 by rw [← pow_add]]
    calc η₀ / 5 * (S.L : ℝ) ^ 4 * (ω ^ (n - j - 2) * (S.L : ℝ) ^ (4 * (n - j))) ≤
        η₀ / 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ 8 :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = _ := by ring
  have hd0 : 0 ≤ η₀ / 5 * ω ^ (n - j - 2) := by positivity
  calc ζx * (6 * (42 * (η₀ / 5 * ω ^ (n - j - 2)) * K * (a0 S / plaqUnit (S := S) x) ^ 4))
      ≤ 1 * (6 * (42 * (η₀ / 5 * ω ^ (n - j - 2)) * K * (a0 S / plaqUnit (S := S) x) ^ 4)) := by
        gcongr
        exact hζ.2
    _ = 252 * K * (η₀ / 5 * ω ^ (n - j - 2) * (a0 S / plaqUnit (S := S) x) ^ 4) := by ring
    _ ≤ 252 * K * (η₀ / 5 * ω ^ (n - j - 2) * ((S.L : ℝ) / (S.L : ℝ) ^ j) ^ 4) := by gcongr
    _ ≤ 252 * K * (η₀ / 5 * (S.L : ℝ) ^ 12 / (S.L : ℝ) ^ (4 * n)) := by gcongr
    _ = _ := by ring

variable [NeZero N]

/-- **The action of a weight at a field bounded in the units of the layers** (Core, the proof of
`lem:remainder-local`, "The parameters", with `lem:step-field`(i)): for a form `𝐀₀` with
`‖𝐀₀‖_y ≤ ρ/2` and an increment `Δ` with `‖Δ‖_y ≤ (η₀/5)ω^{(n - j(y) - 1)₊}`
(`eq:step-field-block`), `ωL⁸ ≤ 1`, on a sequence whose sites have scales at most `n`, and a weight
`ζ` with values in `[0, 1]` at whose support the transports have `‖Ad^{±1}‖ ≤ 2` and the plaquettes
are within `α(a₀/a(x))²` of `id`, `|Φ_ζ(𝐀₀ + Δ) - Φ_ζ(𝐀₀)|` is at most the number of sites of the
support of `ζ` times `252(√Nα + 10ρ)(η₀/5)L¹²/L^{4n}`.  Upstream's `fBox_bound` is the case of
the weight `ζ_□` of a cube of the step. -/
theorem phiBox_sub_le_card_mul_of_yNorm (hRM : (S.L : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRM1 : 1 ≤ S.R * S.L ^ S.mM) (n : ℕ) (hsc : ∀ x : Fine, S.toDomSeq.sc x ≤ n)
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (A₀ Δ : Forms) (ζ : Fine → ℝ)
    (hζ : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) {ρ α η₀ ω : ℝ} (hρ : 0 < ρ) (hρs : ρ ≤ 1 / 512)
    (hα : 0 ≤ α) (hsm : Real.sqrt N * α ≤ 1 / 512) (hη₀ : 0 < η₀) (h4 : 4 * (η₀ / 5) ≤ ρ)
    (hω : 0 < ω) (hωL : ω * (S.L : ℝ) ^ 8 ≤ 1)
    (hA₀ : ∀ y : Bp S, yNorm U β A₀ y ≤ ρ / 2)
    (hΔ : ∀ y : Bp S, yNorm U β Δ y ≤ η₀ / 5 * ω ^ (n - S.toDomSeq.sc y.1 - 1))
    (hU : ∀ x : Fine, ζ x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
      (∀ Z : Mat, ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖) ∧ (∀ Z : Mat, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖) ∧
      hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
        α * (a0 S / plaqUnit (S := S) x) ^ 2) :
    ‖DirectAction.phiBox ζ U (a0 S) (A₀ + Δ) - DirectAction.phiBox ζ U (a0 S) A₀‖ ≤
      #{x | ζ x ≠ 0} * (252 * (Real.sqrt N * α + 10 * ρ) * (η₀ / 5) * (S.L : ℝ) ^ 12 /
        (S.L : ℝ) ^ (4 * n)) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hω1 : ω ≤ 1 := by
    have : (1 : ℝ) ≤ (S.L : ℝ) ^ 8 := one_le_pow₀ hL1
    nlinarith
  set d : Fine → ℝ := fun x ↦ η₀ / 5 * ω ^ (n - S.toDomSeq.sc x - 2) with hd
  have hdle : ∀ x, d x ≤ η₀ / 5 := fun x ↦ by
    have := pow_le_one₀ hω.le hω1 (n := n - S.toDomSeq.sc x - 2)
    simp only [hd]; nlinarith
  have hdpos : ∀ x, 0 < d x := fun x ↦ by simp only [hd]; positivity
  -- the increment at the corners of a plaquette, whose scales are at least `j(x) - 1`
  have hcorner : ∀ (x : Fine) (μ : Fin 4),
      η₀ / 5 * ω ^ (n - S.toDomSeq.sc (x + unit _ μ) - 1) ≤ d x := by
    intro x μ
    have hs1 := sc_le_succ_of_dF (S := S) (lt_of_le_of_lt (dF_unit_le S hRM1 x μ).1 hRM)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hω.le hω1 (by omega)) (by positivity)
  have hcorner0 : ∀ x : Fine, η₀ / 5 * ω ^ (n - S.toDomSeq.sc x - 1) ≤ d x := fun x ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hω.le hω1 (by omega)) (by positivity)
  have hΔs : ∀ z : Fine, yNorm U β Δ (blkOf z) ≤ η₀ / 5 * ω ^ (n - S.toDomSeq.sc z - 1) :=
    fun z ↦ by
      have h := hΔ (blkOf z)
      rwa [show S.toDomSeq.sc (blkOf z).1 = S.toDomSeq.sc z from sc_bc S.toDomSeq z] at h
  -- the hypotheses of `phiBox_lipschitz`, with the unit `a(x)` of the plaquette
  have hx : ∀ x, ζ x ≠ 0 → a0 S ≤ plaqUnit (S := S) x ∧ 0 ≤ α ∧ 0 < d x ∧ 4 * d x ≤ ρ ∧
      Real.sqrt N * α ≤ 1 / 512 ∧ ∀ μ ν : Fin 4, μ < ν →
        (∀ Z : Mat, ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖) ∧ (∀ Z : Mat, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖) ∧
        hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
          α * (a0 S / plaqUnit (S := S) x) ^ 2 ∧
        (plaqUnit (S := S) x * ‖A₀ μ x‖ ≤ ρ / 2 ∧
          plaqUnit (S := S) x * ‖A₀ ν (x + unit _ μ)‖ ≤ ρ / 2 ∧
          plaqUnit (S := S) x * ‖A₀ μ (x + unit _ ν)‖ ≤ ρ / 2 ∧
          plaqUnit (S := S) x * ‖A₀ ν x‖ ≤ ρ / 2 ∧
          plaqUnit (S := S) x ^ 2 * ‖Dcov U A₀ (a0 S) μ ν x‖ ≤ ρ ∧
          plaqUnit (S := S) x ^ 2 * ‖Dcov U A₀ (a0 S) ν μ x‖ ≤ ρ) ∧
        (plaqUnit (S := S) x * ‖Δ μ x‖ ≤ d x ∧ plaqUnit (S := S) x * ‖Δ ν (x + unit _ μ)‖ ≤ d x ∧
          plaqUnit (S := S) x * ‖Δ μ (x + unit _ ν)‖ ≤ d x ∧
          plaqUnit (S := S) x * ‖Δ ν x‖ ≤ d x ∧
          plaqUnit (S := S) x ^ 2 * ‖Dcov U Δ (a0 S) μ ν x‖ ≤ 2 * d x ∧
          plaqUnit (S := S) x ^ 2 * ‖Dcov U Δ (a0 S) ν μ x‖ ≤ 2 * d x) := by
    intro x hζx
    refine ⟨le_max_left _ _, hα, hdpos x, by linarith [hdle x], hsm, fun μ ν hμν ↦ ?_⟩
    obtain ⟨hU1, hU2, hU3⟩ := hU x hζx μ ν hμν
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := plaq_bonds_of_yNorm hRM hRM1 U β A₀ x μ ν
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := plaq_bonds_of_yNorm hRM hRM1 U β Δ x μ ν
    have hd2 : d x ≤ 2 * d x := by linarith [hdpos x]
    exact ⟨hU1, hU2, hU3, ⟨a1.trans (hA₀ _), a2.trans (hA₀ _), a3.trans (hA₀ _),
      a4.trans (hA₀ _), a5.trans ((hA₀ _).trans (by linarith)),
      a6.trans ((hA₀ _).trans (by linarith))⟩,
      ⟨b1.trans ((hΔs x).trans (hcorner0 x)), b2.trans ((hΔs _).trans (hcorner x μ)),
        b3.trans ((hΔs _).trans (hcorner x ν)), b4.trans ((hΔs x).trans (hcorner0 x)),
        b5.trans (((hΔs x).trans (hcorner0 x)).trans hd2),
        b6.trans (((hΔs x).trans (hcorner0 x)).trans hd2)⟩⟩
  refine (DirectAction.phiBox_lipschitz (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) U A₀ Δ ζ
    (fun x ↦ (hζ x).1) (a0_pos S) hρ hρs plaqUnit (fun _ ↦ α) d fun x h ↦
      ⟨(hx x h).1, (hx x h).2.1, (hx x h).2.2.1, (hx x h).2.2.2.1, (hx x h).2.2.2.2.1,
        fun μ ν hμν ↦ Or.inr ((hx x h).2.2.2.2.2 μ ν hμν)⟩).trans ?_
  -- the sum over the support of `ζ`, each site costing at most `c`
  set c := 252 * (Real.sqrt N * α + 10 * ρ) * (η₀ / 5) * (S.L : ℝ) ^ 12 / (S.L : ℝ) ^ (4 * n)
  have hsite : ∀ x : Fine, ζ x * (6 * (42 * d x * (Real.sqrt N * α + 10 * ρ) *
      (a0 S / plaqUnit (S := S) x) ^ 4)) ≤ if ζ x ≠ 0 then c else 0 := by
    intro x
    split_ifs with hζx
    · exact zeta_mul_site_le (hsc x) (hζ x) (by positivity) hη₀ hω hωL
    · push Not at hζx
      rw [hζx, zero_mul]
  calc ∑ x, ζ x * (6 * (42 * d x * (Real.sqrt N * α + 10 * ρ) * (a0 S / plaqUnit (S := S) x) ^ 4))
      ≤ ∑ x : Fine, (if ζ x ≠ 0 then c else 0) := sum_le_sum fun x _ ↦ hsite x
    _ = #{x | ζ x ≠ 0} * c := by
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]

end WalkFamilies

namespace RetainedGauge

open Lattices SeqDom SequenceAverages WalkFamilies SFBounds

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {U : Config N (SequenceAverages.N0 S)} {α : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A regular field is small at the plaquettes in their units** (Core `def:regular-field`, as
used in the proof of `lem:remainder-local`): for a regular field `U` of a sequence of the
separation product `RM > 2L`, at every site `x` the transports have `‖Ad‖ ≤ 2` (they lie in `G`),
and the plaquette at `x` is within `α(a₀/a(x))²` of `id`, `a(x) = max(a₀, a_{j(x)}/L)` the unit of
the plaquette: its corners are within `2L` of `x` in the distance of the sequence, so they have
scales at least `j(x) - 1` and lie in `Ω_{j(x) - 1}`, where the plaquettes are within
`α(a₀/a_{j(x)-1})²` of `id`. -/
theorem RegularField.norm_Ad_le_and_hs_plaq_sub_one_le (hU : RegularField S hG U α)
    (hRM : 2 * (S.L : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hRM1 : 1 ≤ S.R * S.L ^ S.mM)
    (x : Site (SequenceAverages.N0 S)) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    (∀ Z : Mat, ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖) ∧
      hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
        α * (a0 S / plaqUnit (S := S) x) ^ 2 := by
  refine ⟨fun Z ↦ ?_, ?_⟩
  · rw [G.opNorm_Ad (hU.1 μ x) Z]
    linarith [norm_nonneg Z]
  set j := S.toDomSeq.sc x - 1
  have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  -- the points within `2L` of `x` lie in `Ω_{j(x) - 1}`
  have hmem : ∀ z, S.dF z x ≤ 2 * S.L → z ∈ S.ef ⁻¹' S.Ω j := fun z hz ↦ by
    have h := sc_le_succ_of_dF (S := S) (x := z) (x' := x) (hz.trans_lt hRM)
    exact (S.mem_toDomSeq_Ω).1 ((S.toDomSeq.mem_iff z j).2 (by omega))
  have hunit : ∀ (z : Site (SequenceAverages.N0 S)) (ρ : Fin 4), S.dF (z + unit _ ρ) z ≤ S.L :=
    fun z ρ ↦ (S.dF_comm _ _).trans_le (dF_unit_le S hRM1 z ρ).1
  have h0 : x ∈ S.ef ⁻¹' S.Ω j := hmem x (by rw [S.dF_self]; positivity)
  have h1 : ∀ ρ, x + unit _ ρ ∈ S.ef ⁻¹' S.Ω j := fun ρ ↦ hmem _ ((hunit x ρ).trans (by linarith))
  have h2 : x + unit _ μ + unit _ ν ∈ S.ef ⁻¹' S.Ω j := hmem _ <| by
    linarith [S.dF_triangle (x + unit _ μ + unit _ ν) (x + unit _ μ) x, hunit (x + unit _ μ) ν,
      hunit x μ]
  have h := (hU.2 j ((Nat.sub_le _ _).trans (S.toDomSeq.sc_le x))).1 μ ν x hμν ⟨h0, h1 μ, h1 ν, h2⟩
  rwa [plaqUnit_eq_sp]

end RetainedGauge

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
  Transports SFBounds

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {U : Config N (SequenceAverages.N0 S)} {α : ℝ}

/-- **The action of a weight at a field bounded in the units of the layers, at a regular
background** (Core, the proof of `lem:remainder-local`, "The parameters", with
`lem:step-field`(i) and `def:regular-field`): `phiBox_sub_le_card_mul_of_yNorm` at the form
`𝐀₀ = 0` with `ρ = 1/512`, the transports and plaquettes being those of a regular field
(`RetainedGauge.RegularField.norm_Ad_le_and_hs_plaq_sub_one_le`). -/
theorem norm_phiBox_le_card_mul_of_regularField
    (hRM : 2 * (S.L : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hRM1 : 1 ≤ S.R * S.L ^ S.mM) (n : ℕ)
    (hsc : ∀ x : Site (SequenceAverages.N0 S), S.toDomSeq.sc x ≤ n)
    (hU : RetainedGauge.RegularField S hG U α) (β : ℝ) (Δ : Form1 N (SequenceAverages.N0 S))
    (ζ : Site (SequenceAverages.N0 S) → ℝ) (hζ : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) {η₀ ω : ℝ}
    (hα : 0 ≤ α) (hsm : Real.sqrt N * α ≤ 1 / 512) (hη₀ : 0 < η₀)
    (h4 : 4 * (η₀ / 5) ≤ 1 / 512) (hω : 0 < ω) (hωL : ω * (S.L : ℝ) ^ 8 ≤ 1)
    (hΔ : ∀ y : Bp S, yNorm U β Δ y ≤ η₀ / 5 * ω ^ (n - S.toDomSeq.sc y.1 - 1)) :
    ‖DirectAction.phiBox ζ U (a0 S) Δ‖ ≤
      #{x | ζ x ≠ 0} * (252 * (Real.sqrt N * α + 10 * (1 / 512)) * (η₀ / 5) * (S.L : ℝ) ^ 12 /
        (S.L : ℝ) ^ (4 * n)) := by
  have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have h := phiBox_sub_le_card_mul_of_yNorm (by linarith) hRM1 n hsc U β 0 Δ ζ hζ
    (ρ := 1 / 512) (by norm_num) le_rfl hα hsm hη₀ h4 hω hωL
    (fun y ↦ by rw [yNorm_zero]; norm_num) hΔ fun x _ μ ν hμν ↦
      ⟨(hU.norm_Ad_le_and_hs_plaq_sub_one_le hRM hRM1 x hμν.ne).1,
        (hU.norm_Ad_le_and_hs_plaq_sub_one_le hRM hRM1 x hμν.ne').1,
        (hU.norm_Ad_le_and_hs_plaq_sub_one_le hRM hRM1 x hμν.ne).2⟩
  rwa [zero_add, DirectAction.phiBox_zero, sub_zero] at h

end WalkFamilies

end CoreLean
