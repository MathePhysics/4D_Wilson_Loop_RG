module

public import CoreLean.SS3
public import CoreLean.WilsonLoop.Core.BondsInEmpty
public import CoreLean.WilsonLoop.Core.MovedPairs
public import CoreLean.WilsonLoop.Core.ProductLipschitz

/-!
# The configuration of a moved pair — `prop:space-stability`(i), the first entry

The moved pair `(e^{ia₀𝐀}𝐔, 𝐉')` of a pair `(𝐔, 𝐉)` with the representative `𝐔 = e^{ia₀A'}U` of
`def:pair-space` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:space-stability`,
`eq:moved-pair`) has the representative `e^{ia₀𝐀}𝐔 = e^{ia₀𝔷'}U` with the same real part `U` and
the form `𝔷' = a₀⁻¹Ψ(a₀𝐀, a₀A')` of `lem:product` (`movedForm`).  The proof of
`prop:space-stability`(i), in its parts "The complex part", "The first differences with respect
to the two configurations" and "The plaquettes", bounds `𝔷'` with `α₁ + 2ρ` and the plaquettes of
the moved configuration with `α₀ + 10ρ`.  This file does so for our pairs (`IsPairSpaceConfigRep`)
and fields of the size `ρ` (`IsFieldOfSize`; the function `ψ'` of the move does not enter the
configuration), bond by bond and plaquette by plaquette, from upstream's estimates at one bond or
one plaquette.

## Main definitions

* `CoreLean.WilsonLoop.movedForm a 𝐀 A'`: the form `a⁻¹Ψ(a𝐀, aA')` of the product
  `e^{ia𝐀}e^{iaA'}` (`lem:product`).

## Main statements

* `CoreLean.WilsonLoop.IsPairSpaceConfigRep.sq_mul_norm_Dfw_toConfig_le`:
  `a_j² ‖D_{𝐔,μ}𝐀_ν‖ ≤ 2ρ` at the plaquettes of `X` (`eq:difference-of-differences`).
* `CoreLean.WilsonLoop.IsPairSpaceConfigRep.hs_plaq_move_sub_one_le`: the plaquettes of the moved
  pair are at most `(α₀ + 10ρ)(a₀/a_j)²` (`cor:moved-plaquette`).
* `CoreLean.WilsonLoop.IsPairSpaceConfigRep.move`: the configuration of the moved pair has the
  conditions of `def:pair-space` with `(α₀ + 10ρ, α₁ + 2ρ)`, the real part `U` and the form `𝔷'`.
* `CoreLean.WilsonLoop.IsPairSpaceConfigRep.of_eq_empty`: on the empty set the conditions hold
  for all data; `IsShiftOfSize.nonneg`: on a nonempty set a shift has a nonnegative size.

## Implementation notes

* **Why not upstream's statement.**  Upstream has proved `prop:space-stability`(i) on its pairs
  (`RetainedSmallField.space_stability_i`), on the torus, with the suprema of its
  `RetainedSmallField.PairConditions`; ours are the pointwise conditions on the bonds, plaquettes
  and boxes of `X` (`IsPairSpaceConfigRep`), whose plaquettes, as upstream's and the Core's `S_p`,
  carry both orientations.  Upstream's estimates at one bond or one plaquette apply directly:
  `RetainedSmallField.psi_bond`, `psi_difference` (`lem:product`), `SpaceStability.moved_field`,
  `moved_difference`,
  `RetainedSmallField.Ad_moved_le`, `dcov_moved_le` (`eq:difference-of-differences`) and
  `MovedPlaquette.moved_plaquette_cfg` (`cor:moved-plaquette`).  The suprema of upstream's
  assembly are replaced by the pointwise bounds of our conditions.
* The smallness is asked in the form of upstream's estimates: `512 α₁ ≤ 1`, `√N α₀ ≤ 1/512`,
  `0 ≤ ρ ≤ 1/512`; `Core/SpaceStability.lean` derives them from `α₀ + α₁, ρ ≤ c₁₃`.

## References

* Core `prop:space-stability`(i), `def:pair-space`, `eq:shift-domain`, `eq:moved-pair`,
  `lem:product`, `eq:difference-of-differences`, `cor:moved-plaquette`.
-/

@[expose] public section

open Finset Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

/-! ### The form of the product -/

/-- **The form of the product `e^{ia𝐀}e^{iaA'}`** (Core `lem:product`, the proof of
`prop:space-stability`(i), "The complex part"): `𝔷' = a⁻¹Ψ(a𝐀, aA')` bond by bond, so that
`e^{ia𝔷'} = e^{ia𝐀}e^{iaA'}` when `a‖𝐀‖, a‖A'‖ ≤ 1/32` (`RetainedSmallField.psi_bond`). -/
def movedForm (a : ℝ) (A A' : Form1 N n) : Form1 N n :=
  fun μ x ↦ (a : ℂ)⁻¹ • psi ((a : ℂ) • A μ x) ((a : ℂ) • A' μ x)

theorem movedForm_apply (a : ℝ) (A A' : Form1 N n) (μ : Fin 4) (x : Site n) :
    movedForm a A A' μ x = (a : ℂ)⁻¹ • psi ((a : ℂ) • A μ x) ((a : ℂ) • A' μ x) :=
  rfl

/-- **The quadratic error in the form of a product** (Core, `eq:product-lipschitz` at
`(0, 0)`), with the radius `1/8` and the constant `64` of `lem:product`. -/
theorem norm_movedForm_sub_sub_le {a : ℝ} (ha : 0 < a) (A A' : Form1 N n)
    {μ : Fin 4} {x : Site n} (hA : a * ‖A μ x‖ ≤ 1 / 8) (hA' : a * ‖A' μ x‖ ≤ 1 / 8) :
    ‖movedForm a A A' μ x - A' μ x - A μ x‖ ≤ 64 * a * ‖A' μ x‖ * ‖A μ x‖ := by
  have h₀ : a * ‖(0 : Mat)‖ ≤ 1 / 8 := by simp
  have h := norm_inv_smul_psi_sub_sub_sub_le ha h₀ h₀ hA hA'
  rw [sub_right_comm, movedForm_apply, mul_assoc (64 * a)]
  simpa only [smul_zero, psi_zero_left (show ‖(0 : Mat)‖ < 1 / 4 by norm_num), sub_zero,
    norm_zero, zero_mul, add_zero] using h

/-- **`lem:product` for the form of the product**: `‖𝔷' - A' - 𝐀‖ ≤ 256 a ‖A'‖‖𝐀‖` at a bond
where `a‖𝐀‖, a‖A'‖ ≤ 1/32` (`norm_movedForm_sub_sub_le`, `eq:product-lipschitz`). -/
theorem norm_movedForm_sub_sub_le_of_le_one_div_32 {a : ℝ} (ha : 0 < a) (A A' : Form1 N n)
    {μ : Fin 4} {x : Site n} (hA : a * ‖A μ x‖ ≤ 1 / 32) (hA' : a * ‖A' μ x‖ ≤ 1 / 32) :
    ‖movedForm a A A' μ x - A' μ x - A μ x‖ ≤ 256 * a * ‖A' μ x‖ * ‖A μ x‖ := by
  refine (norm_movedForm_sub_sub_le ha A A' (hA.trans (by norm_num))
    (hA'.trans (by norm_num))).trans ?_
  gcongr
  norm_num

/-- **The moved configuration at a real spacing is upstream's moved configuration**:
`e^{ia𝐀}U` (`expMul`) is `MovedPlaquette.move U 𝐀 a` of `cor:moved-plaquette`. -/
theorem expMul_ofReal [NeZero n] (a : ℝ) (A : Form1 N n) (U : Config N n) :
    expMul (a : ℂ) A U = MovedPlaquette.move U A a := by
  funext μ x
  rw [expMul, MovedPlaquette.move, mul_smul]

/-! ### The conditions on the empty set -/

variable {G : GaugeGroup N}

/-- A gauge condition on an empty set of the covering space holds for every bound. -/
theorem HasGaugeOn.of_eq_empty {a s r : ℝ} {U : Config N n} {D : Set (Fin 4 → ℤ)} (hD : D = ∅) :
    HasGaugeOn G a U D s r :=
  ⟨fun _ ↦ 1, 0, fun _ z hz ↦ by simp [hD] at hz, fun _ _ z hz ↦ by simp [hD] at hz⟩

/-- **The conditions of `def:pair-space` on the configuration hold on the empty set** for all
data: they are conditions at the bonds, plaquettes and boxes of `X`. -/
theorem IsPairSpaceConfigRep.of_eq_empty {C : CubeSystem} {Br : ℝ} {j : ℕ}
    {X : Finset (Site C.size)} (hX : X = ∅) {α₀ α₁ : ℝ} (q : PairOn N X) (U : SupportField G X)
    (A' : Form1 N C.size) : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A' := by
  subst hX
  have hb (b : Fin 4 × Site C.size) : b ∉ bondsIn (∅ : Finset (Site C.size)) := by
    simp [bondsIn_empty]
  exact
    { eq := fun b ↦ absurd b.2 (hb _)
      plaq_le := fun x μ ν _ h ↦ by simpa using h (mem_plaqCorners_self x μ ν)
      box := fun B _ _ hB ↦ HasGaugeOn.of_eq_empty <|
        Set.eq_empty_of_forall_notMem fun z hz ↦ by simpa using hB z hz
      form_mem := fun b h ↦ absurd h (hb b)
      form_le := fun b h ↦ absurd h (hb b)
      grad_le := fun x μ ν h ↦ by simpa using h (mem_plaqCorners_self x μ ν)
      plaq_pair_le := fun x μ ν _ h ↦ by simpa using h (mem_plaqCorners_self x μ ν) }

/-- **A shift on a nonempty set has a nonnegative size**: `a_j² ‖ψ'(x)‖ ≤ ρ` at a site of `X`. -/
theorem IsShiftOfSize.nonneg {S : Scales} {U : Config N S.size} {X : Finset (Site S.size)} {j : ℕ}
    {β ρ : ℝ} {A : Form1 N S.size} {ψ : Form0 N S.size} (h : IsShiftOfSize S U X j β ρ A ψ)
    (hX : X.Nonempty) : 0 ≤ ρ :=
  let ⟨x, hx⟩ := hX
  (by positivity : (0 : ℝ) ≤ S.spacing j ^ 2 * ‖ψ x‖).trans (h.forms.ψ_le x hx hx)

/-! ### The moved configuration -/

section Move

variable [NeZero N] {C : CubeSystem} {Br : ℝ} {j : ℕ} {X : Finset (Site C.size)}
  {α₀ α₁ ρ : ℝ} {q : PairOn N X} {U : SupportField G X} {A' A : Form1 N C.size}
  {ψ : Form0 N C.size}

namespace IsPairSpaceConfigRep

omit [NeZero N] in
/-- `a₀ ‖A'‖ ≤ 1/32` at the bonds of `X`, for `512 α₁ ≤ 1`. -/
theorem spacing_zero_mul_norm_le (hq : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A')
    (hα₁ : 512 * α₁ ≤ 1) {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn X) :
    C.spacing 0 * ‖A' b.1 b.2‖ ≤ 1 / 32 := by
  have := mul_le_mul_of_nonneg_right (C.spacing_monotone j.zero_le) (norm_nonneg (A' b.1 b.2))
  linarith [hq.form_le b hb]

omit [NeZero N] in
/-- The configuration of the pair at a bond of `X` is `e^{ia₀A'}U`, continued by `1`. -/
theorem toConfig_eq (hq : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A') {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn X) :
    q.toConfig b.1 b.2 =
      expU ((I * (C.spacing 0 : ℂ)) • A' b.1 b.2) * (U.extend 1).toConfig b.1 b.2 := by
  rw [PairOn.toConfig_of_mem q hb, hq.eq, GField.toConfig_apply, SupportField.extend_of_mem 1 U hb]

/-- **`a_j² ‖D_{𝐔,μ}𝐀_ν‖ ≤ 2ρ`** (Core, the proof of `prop:space-stability`(i), "The first
differences with respect to the two configurations", `eq:difference-of-differences`): for a field
`𝐀` of the size `ρ` with respect to the real part `U`, the differences with respect to the
configuration `𝐔 = e^{ia₀A'}U` of the pair differ from those with respect to `U` by at most
`8‖A'‖‖𝐀‖`, so that `a_j² ‖∇_𝐔𝐀‖ ≤ ρ + 8α₁ρ ≤ 2ρ` at the plaquettes of `X`. -/
theorem sq_mul_norm_Dfw_toConfig_le (hq : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A')
    (hα₁ : 512 * α₁ ≤ 1) (hA : IsFieldOfSize C.toScales (U.extend 1).toConfig X j ρ A)
    {x : Site C.size} {μ ν : Fin 4} (hx : plaqCorners x μ ν ⊆ X) :
    C.spacing j ^ 2 * ‖Dfw (C.spacing 0 : ℂ) q.toConfig μ (A ν) x‖ ≤ 2 * ρ := by
  obtain ⟨hx₀, hxμ, -, hxμν⟩ := plaqCorners_subset_iff.1 hx
  have hbμ : (μ, x) ∈ bondsIn X := mem_bondsIn.2 ⟨hx₀, hxμ⟩
  have hbν : (ν, x + unit _ μ) ∈ bondsIn X := mem_bondsIn.2 ⟨hxμ, hxμν⟩
  set V := (U.extend 1).toConfig
  set W := A ν (x + unit _ μ)
  have hd : ‖Dfw (C.spacing 0 : ℂ) q.toConfig μ (A ν) x - Dfw (C.spacing 0 : ℂ) V μ (A ν) x‖ ≤
      8 * ‖A' μ x‖ * ‖W‖ := by
    rw [Dfw, Dfw, hq.toConfig_eq hbμ]
    exact RetainedSmallField.dcov_moved_le (C.spacing_pos 0)
      (hq.spacing_zero_mul_norm_le hα₁ hbμ) ((U.extend 1) μ x).2 W (A ν x)
  -- `a_j² ‖D_𝐔 𝐀‖ ≤ a_j² ‖D_U 𝐀‖ + 8 (a_j ‖A'‖)(a_j ‖𝐀‖) ≤ ρ + 8 α₁ ρ`
  have hz : C.spacing j * ‖A' μ x‖ ≤ α₁ := hq.form_le (μ, x) hbμ
  have hW : C.spacing j * ‖W‖ ≤ ρ := hA.A_le (ν, x + unit _ μ) hbν
  have hj := C.spacing_pos j
  have hW₀ : 0 ≤ C.spacing j * ‖W‖ := by positivity
  have hρ₀ : 0 ≤ ρ := hW₀.trans hW
  have hprod : (C.spacing j * ‖A' μ x‖) * (C.spacing j * ‖W‖) ≤ α₁ * ρ :=
    mul_le_mul hz hW hW₀ ((by positivity : (0 : ℝ) ≤ C.spacing j * ‖A' μ x‖).trans hz)
  have h₈ := mul_le_mul_of_nonneg_right (show 8 * α₁ ≤ 1 by linarith) hρ₀
  calc C.spacing j ^ 2 * ‖Dfw (C.spacing 0 : ℂ) q.toConfig μ (A ν) x‖
      ≤ C.spacing j ^ 2 * (‖Dfw (C.spacing 0 : ℂ) V μ (A ν) x‖ + 8 * ‖A' μ x‖ * ‖W‖) :=
        mul_le_mul_of_nonneg_left ((norm_le_insert' _ _).trans (add_le_add le_rfl hd))
          (sq_nonneg _)
    _ = C.spacing j ^ 2 * ‖Dfw (C.spacing 0 : ℂ) V μ (A ν) x‖ +
          8 * ((C.spacing j * ‖A' μ x‖) * (C.spacing j * ‖W‖)) := by ring
    _ ≤ 2 * ρ := by linarith [hA.grad_le x μ ν hx]

/-- **The plaquettes of the moved pair** (Core, the proof of `prop:space-stability`(i), "The
plaquettes", `cor:moved-plaquette`): for a field `𝐀` of the size `0 ≤ ρ ≤ 1/512` with respect
to the real part, `|(e^{ia₀𝐀}𝐔)(∂p) - 1| ≤ (α₀ + 10ρ)(a₀/a_j)²` at the plaquettes
`p = p_{μν}(x)`, `μ ≠ ν`, of `X` of both orientations, when `512 α₁ ≤ 1` and `√N α₀ ≤ 1/512`. -/
theorem hs_plaq_move_sub_one_le (hq : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A') (hα₀ : 0 ≤ α₀)
    (hsm : Real.sqrt N * α₀ ≤ 1 / 512) (hα₁ : 512 * α₁ ≤ 1) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 512)
    (hA : IsFieldOfSize C.toScales (U.extend 1).toConfig X j ρ A) (hG : G.LieInput)
    {x : Site C.size} {μ ν : Fin 4} (hμν : μ ≠ ν) (hx : plaqCorners x μ ν ⊆ X) :
    hs (((plaq (q.move (C.spacing 0) hG A ψ).toConfig μ ν x : GLN) : Mat) - 1) ≤
      (α₀ + 10 * ρ) * (C.spacing 0 / C.spacing j) ^ 2 := by
  obtain ⟨hx₀, hxμ, hxν, hxμν⟩ := plaqCorners_subset_iff.1 hx
  have hxνμ : x + unit _ ν + unit _ μ ∈ X := by rwa [add_right_comm]
  have hAd {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn X) (Z : Mat) :
      ‖Ad (q.toConfig b.1 b.2) Z‖ ≤ 2 * ‖Z‖ := by
    rw [hq.toConfig_eq hb]
    exact RetainedSmallField.Ad_moved_le (C.spacing_pos 0) (hq.spacing_zero_mul_norm_le hα₁ hb)
      ((U.extend 1) b.1 b.2).2 Z
  have hAb {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn X) : C.spacing j * ‖A b.1 b.2‖ ≤ ρ :=
    hA.A_le b hb
  -- `cor:moved-plaquette`: `|(e^{ia₀𝐀}𝐔)(∂p) - 𝐔(∂p)| ≤ 10ρ(a₀/a_j)²`
  have hmove : hs (((plaq (MovedPlaquette.move q.toConfig A (C.spacing 0)) μ ν x : GLN) : Mat) -
        ((plaq q.toConfig μ ν x : GLN) : Mat)) ≤
      ‖((plaq (MovedPlaquette.move q.toConfig A (C.spacing 0)) μ ν x : GLN) : Mat) -
        ((plaq q.toConfig μ ν x : GLN) : Mat)‖ ∧
      ‖((plaq (MovedPlaquette.move q.toConfig A (C.spacing 0)) μ ν x : GLN) : Mat) -
        ((plaq q.toConfig μ ν x : GLN) : Mat)‖ ≤ 10 * ρ * (C.spacing 0 / C.spacing j) ^ 2 := by
    refine MovedPlaquette.moved_plaquette_cfg NeZero.one_le q.toConfig A μ ν x (C.spacing_pos 0)
      (C.spacing_monotone (Nat.zero_le j)) hα₀ hρ₀ ?_ ?_ (hq.plaq_pair_le x μ ν hμν hx) ?_ ?_ ?_ ?_
      (hq.sq_mul_norm_Dfw_toConfig_le hα₁ hA hx)
      (hq.sq_mul_norm_Dfw_toConfig_le hα₁ hA (plaqCorners_comm x μ ν ▸ hx)) hsm hρ
    · exact hAd (b := (μ, x)) (mem_bondsIn.2 ⟨hx₀, hxμ⟩)
    · exact hAd (b := (ν, x)) (mem_bondsIn.2 ⟨hx₀, hxν⟩)
    · exact hAb (b := (μ, x)) (mem_bondsIn.2 ⟨hx₀, hxμ⟩)
    · exact hAb (b := (ν, x + unit _ μ)) (mem_bondsIn.2 ⟨hxμ, hxμν⟩)
    · exact hAb (b := (μ, x + unit _ ν)) (mem_bondsIn.2 ⟨hxν, hxνμ⟩)
    · exact hAb (b := (ν, x)) (mem_bondsIn.2 ⟨hx₀, hxν⟩)
  -- the moved configuration on the bonds of `X`
  have hplaq : plaq (q.move (C.spacing 0) hG A ψ).toConfig μ ν x =
      plaq (MovedPlaquette.move q.toConfig A (C.spacing 0)) μ ν x := by
    rw [plaq_congr_of_bondsIn (q.toConfig_move A ψ) hx, expMul_ofReal]
  have htri := hs_add_le
    (((plaq (MovedPlaquette.move q.toConfig A (C.spacing 0)) μ ν x : GLN) : Mat) -
      ((plaq q.toConfig μ ν x : GLN) : Mat)) (((plaq q.toConfig μ ν x : GLN) : Mat) - 1)
  rw [sub_add_sub_cancel] at htri
  rw [hplaq]
  have := hq.plaq_pair_le x μ ν hμν hx
  linarith [hmove.1, hmove.2]

omit [NeZero N] in
/-- **The form of the moved representative at a bond** (Core, the proof of
`prop:space-stability`(i), "The complex part"): `a_j ‖𝔷'‖ ≤ α₁ + 2ρ`, with
`‖𝔷' - A' - 𝐀‖ ≤ 256 a₀ ‖A'‖‖𝐀‖` (`lem:product`). -/
theorem spacing_mul_norm_movedForm_le (hq : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A')
    (hα₁ : 512 * α₁ ≤ 1) (hρ : 32 * ρ ≤ 1)
    (hA : IsFieldOfSize C.toScales (U.extend 1).toConfig X j ρ A) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn X) :
    C.spacing j * ‖movedForm (C.spacing 0) A A' b.1 b.2‖ ≤ α₁ + 2 * ρ := by
  have hz := hq.form_le b hb
  have hAb := hA.A_le b hb
  have hj := C.spacing_pos j
  have hρ₀ : 0 ≤ ρ := (by positivity : (0 : ℝ) ≤ C.spacing j * ‖A b.1 b.2‖).trans hAb
  have hA₀ : C.spacing 0 * ‖A b.1 b.2‖ ≤ 1 / 32 := by
    have := mul_le_mul_of_nonneg_right (C.spacing_monotone j.zero_le) (norm_nonneg (A b.1 b.2))
    linarith
  have h := norm_movedForm_sub_sub_le_of_le_one_div_32 (C.spacing_pos 0) A A' hA₀
    (hq.spacing_zero_mul_norm_le hα₁ hb)
  refine SpaceStability.moved_field (C.spacing_pos 0) (C.spacing_monotone j.zero_le) (norm_nonneg _)
    (norm_nonneg _) hz hAb hρ₀ (by linarith) ?_
  have h₁ := norm_le_insert' (movedForm (C.spacing 0) A A' b.1 b.2 - A' b.1 b.2) (A b.1 b.2)
  have h₂ := norm_le_insert' (movedForm (C.spacing 0) A A' b.1 b.2) (A' b.1 b.2)
  linarith

/-- **The differences of the form of the moved representative** (Core, the proof of
`prop:space-stability`(i), "The complex part"): `a_j² ‖∇_U 𝔷'‖ ≤ α₁ + 2ρ` at the plaquettes of
`X`, with `‖∇_U𝔷' - ∇_U A' - ∇_U 𝐀‖ ≤ 256 a₀ (‖A'‖‖∇_U𝐀‖ + ‖𝐀‖‖∇_U A'‖)` (`lem:product`). -/
theorem sq_mul_norm_Dfw_movedForm_le (hq : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A')
    (hα₁ : 512 * α₁ ≤ 1) (hρ : 32 * ρ ≤ 1)
    (hA : IsFieldOfSize C.toScales (U.extend 1).toConfig X j ρ A)
    {x : Site C.size} {μ ν : Fin 4} (hx : plaqCorners x μ ν ⊆ X) :
    C.spacing j ^ 2 *
        ‖Dfw (C.spacing 0 : ℂ) (U.extend 1).toConfig μ (movedForm (C.spacing 0) A A' ν) x‖ ≤
      α₁ + 2 * ρ := by
  obtain ⟨hx₀, hxμ, hxν, hxμν⟩ := plaqCorners_subset_iff.1 hx
  have hb₁ : (ν, x) ∈ bondsIn X := mem_bondsIn.2 ⟨hx₀, hxν⟩
  have hb₂ : (ν, x + unit _ μ) ∈ bondsIn X := mem_bondsIn.2 ⟨hxμ, hxμν⟩
  set V := (U.extend 1).toConfig
  set a := C.spacing 0
  have ha := C.spacing_pos 0
  have hj := C.spacing_pos j
  have hA₁ : C.spacing j * ‖A ν x‖ ≤ ρ := hA.A_le (ν, x) hb₁
  have hA₂ : C.spacing j * ‖A ν (x + unit _ μ)‖ ≤ ρ := hA.A_le (ν, x + unit _ μ) hb₂
  have hz₂ : C.spacing j * ‖A' ν (x + unit _ μ)‖ ≤ α₁ := hq.form_le (ν, x + unit _ μ) hb₂
  have hρ₀ : 0 ≤ ρ := (by positivity : (0 : ℝ) ≤ C.spacing j * ‖A ν x‖).trans hA₁
  have small (M : Mat) (c : ℝ) (hM : C.spacing j * ‖M‖ ≤ c) (hc : 32 * c ≤ 1) :
      a * ‖M‖ ≤ 1 / 32 := by
    have := mul_le_mul_of_nonneg_right (C.spacing_monotone j.zero_le) (norm_nonneg M)
    linarith
  -- `lem:product`: `‖D𝔷' - DA' - D𝐀‖ ≤ 256 (‖A'₂‖‖Ad A₂ - A₁‖ + ‖A₁‖‖Ad A'₂ - A'₁‖)`
  have hd : ‖Dfw (a : ℂ) V μ (movedForm a A A' ν) x - Dfw (a : ℂ) V μ (A' ν) x -
      Dfw (a : ℂ) V μ (A ν) x‖ ≤
      256 * (‖A' ν (x + unit _ μ)‖ * ‖Ad (V μ x) (A ν (x + unit _ μ)) - A ν x‖ +
        ‖A ν x‖ * ‖Ad (V μ x) (A' ν (x + unit _ μ)) - A' ν x‖) := by
    exact RetainedSmallField.psi_difference (a₀ := a) (u := V μ x) (A₁ := A ν x)
      (A₂ := A ν (x + unit _ μ)) (z₁ := A' ν x) (z₂ := A' ν (x + unit _ μ)) ha
      ((U.extend 1) μ x).2 (small _ _ hA₁ hρ) (small _ _ hA₂ hρ)
      (hq.spacing_zero_mul_norm_le hα₁ (b := (ν, x)) hb₁)
      (hq.spacing_zero_mul_norm_le hα₁ (b := (ν, x + unit _ μ)) hb₂)
  have hW (f : Form1 N C.size) : ‖Ad (V μ x) (f ν (x + unit _ μ)) - f ν x‖ =
      a * ‖Dfw (a : ℂ) V μ (f ν) x‖ := by
    rw [Dfw, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
      mul_inv_cancel_left₀ ha.ne']
  rw [hW A, hW A'] at hd
  refine SpaceStability.moved_difference ha (C.spacing_monotone j.zero_le) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hz₂ hA₁ (hq.grad_le x μ ν hx)
    (hA.grad_le x μ ν hx) hρ₀ (by linarith) ?_
  have h₁ := norm_le_insert'
    (Dfw (a : ℂ) V μ (movedForm a A A' ν) x - Dfw (a : ℂ) V μ (A' ν) x) (Dfw (a : ℂ) V μ (A ν) x)
  have h₂ := norm_le_insert' (Dfw (a : ℂ) V μ (movedForm a A A' ν) x)
    (Dfw (a : ℂ) V μ (A' ν) x)
  have e : 256 * (‖A' ν (x + unit _ μ)‖ * (a * ‖Dfw (a : ℂ) V μ (A ν) x‖) +
      ‖A ν x‖ * (a * ‖Dfw (a : ℂ) V μ (A' ν) x‖)) =
      256 * a * (‖A' ν (x + unit _ μ)‖ * ‖Dfw (a : ℂ) V μ (A ν) x‖ +
        ‖A ν x‖ * ‖Dfw (a : ℂ) V μ (A' ν) x‖) := by ring
  linarith

/-- **The configuration of the moved pair** (Core `prop:space-stability`(i), the first entry):
if the configuration of a pair satisfies the conditions of `def:pair-space` with the constants
`α₀, α₁ ≥ 0`, the real part `U` and the form `A'`, with `512 α₁ ≤ 1` and `√N α₀ ≤ 1/512`, then the
configuration of the moved pair by a field `𝐀` with values in `𝔤^c` of the size `0 ≤ ρ ≤ 1/512`
satisfies them with `(α₀ + 10ρ, α₁ + 2ρ)`, the same real part `U` and the form
`𝔷' = a₀⁻¹Ψ(a₀𝐀, a₀A')`. -/
theorem move (hq : IsPairSpaceConfigRep C G Br j α₀ α₁ q U A') (hBr : 0 ≤ Br) (hα₀ : 0 ≤ α₀)
    (hsm : Real.sqrt N * α₀ ≤ 1 / 512) (hα₁ : 512 * α₁ ≤ 1) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1 / 512)
    (hG : G.LieInput) (hAl : ∀ μ x, A μ x ∈ G.lieC)
    (hA : IsFieldOfSize C.toScales (U.extend 1).toConfig X j ρ A) :
    IsPairSpaceConfigRep C G Br j (α₀ + 10 * ρ) (α₁ + 2 * ρ) (q.move (C.spacing 0) hG A ψ) U
      (movedForm (C.spacing 0) A A') := by
  have hρ' : 32 * ρ ≤ 1 := by linarith
  have h₀ : α₀ ≤ α₀ + 10 * ρ := by linarith
  -- `lem:product` at a bond of `X`
  have hpsi {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn X) :=
    RetainedSmallField.psi_bond hG (C.spacing_pos 0) (a₀ := C.spacing 0) (A := A b.1 b.2)
      (z := A' b.1 b.2)
      (by
        have := mul_le_mul_of_nonneg_right (C.spacing_monotone j.zero_le) (norm_nonneg (A b.1 b.2))
        linarith [hA.A_le b hb])
      (hq.spacing_zero_mul_norm_le hα₁ hb) (hAl _ _) (hq.form_mem b hb)
  exact
    { eq := fun b ↦ by
        rw [PairOn.move_U, hq.eq, ← mul_assoc, movedForm_apply, (hpsi b.2).1]
      plaq_le := fun x μ ν hμν hx ↦
        (hq.plaq_le x μ ν hμν hx).trans (mul_le_mul_of_nonneg_right h₀ (sq_nonneg _))
      box := fun B hB hs hBX ↦ (hq.box B hB hs hBX).mono_const <|
        mul_le_mul_of_nonneg_left h₀ (boxFactor_nonneg C B j hBr)
      form_mem := fun b hb ↦ (hpsi hb).2.1
      form_le := fun b hb ↦ hq.spacing_mul_norm_movedForm_le hα₁ hρ' hA hb
      grad_le := fun x μ ν hx ↦ hq.sq_mul_norm_Dfw_movedForm_le hα₁ hρ' hA hx
      plaq_pair_le := fun _ _ _ hμν hx ↦
        hq.hs_plaq_move_sub_one_le hα₀ hsm hα₁ hρ₀ hρ hA hG hμν hx }

end IsPairSpaceConfigRep

end Move

end WilsonLoop

end CoreLean
