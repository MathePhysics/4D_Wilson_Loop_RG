module

public import CoreLean.WilsonLoop.Proof.DressedLoopRun
public import CoreLean.WilsonLoop.Proof.ProductionConstant

/-!
# The thresholds of the constants of the class — [WL] `app:constants`(b)

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `app:constants`, group (b)
of the derived constants) fixes the constants of the inductive class in an order: first the reserve
`ν`, with `Λ_*` and before the rate `κ₁` and the block size `M` (`app:conditions`, stage 3), then
the rates, which are formulas in `ν` (`c^T_E = ν/(128 M L)`, `c^Z = ν/(512 M)`) or bounded above
in terms of it (`c_att`, `c'_*`, `ν_×`), then the amplitudes (`C_lt`, `C_χ`, `C_{S'}`, `C_cr`,
`C_𝐑`, `C^𝐑_cr`, …), each bounded below in terms of the rates and of the representations through
`c_𝒞`, and nondecreasing in `c_𝒞`.  Each step of the proof of `thm:inductive-step` asks some of
these bounds.  This file collects them, at a fixed reserve `ν`, as *thresholds* which can be raised
step by step: a cap on every rate other than `ν`, a lower bound on the constants `C_fam`, `C_□`
fixed before `c_𝒞`, and, for every amplitude, a lower bound which is a function of the rates and
nondecreasing in `c_𝒞`.  Two families of thresholds at the same reserve have a common refinement
(their supremum), and every family is met by constants which are nondecreasing in `c_𝒞`.

## Main definitions

* `ClassRates`: the rates of the class fixed with the reserve: those of `DressedLoopConstants`,
  the rate `c_τ` of the small parameters and the rates `ν_×`, `c^R_E`, `c_⋆` of the remainders.
* `clusterTailRate`, `torusRate`, `cornerConstant`: the rates `c^T_E`, `c^Z` of `ν` and the
  constant `C_ζ` of `lem:coefficients`.
* `InductiveAmplitude`: the names of the amplitudes which the thresholds bound below.
* `InductiveThresholds`: at a reserve `ν`, caps on the rates, lower bounds on `C_fam`, `C_□`, and a
  threshold for each amplitude, as a function of the rates nondecreasing in `c_𝒞`; with its order
  and supremum.
* `DressedRunConstants.IsInductiveChoice`: constants of the class meet the thresholds at `c_𝒞`:
  the reserve `ν` and its rates `c^T_E`, `c^Z`, the caps, the thresholds, and the relations of
  `app:constants`(b) among the amplitudes, in the `C_{S'}` of the constants.
* `InductiveThresholds.toConstants` chooses the given rates and clamps raw amplitude bounds at zero.

## Main statements

* `DressedRunConstants.IsInductiveChoice.anti`: constants which meet larger thresholds meet
  smaller ones.
* `InductiveThresholds.isInductiveChoice_toConstants`,
  `InductiveThresholds.monotone_toConstants`: the constants of `toConstants` meet the thresholds
  and are nondecreasing in `c_𝒞` (`DressedRunConstants.AmplitudeLE`).

## Implementation notes

The reserve `ν` indexes the thresholds: it is fixed before them, and the rates `c^T_E`, `c^Z`,
which the remainder bounds of a step use with the exponentials of the cluster tails, are its
formulas at the chosen sizes. Only `c_att`, `c'_*` and `ν_×` have the stated caps in [WL].
Changing `β_d` changes the input domain. The step uses one choice of rates in all four cases.
The relations which read the amplitudes of the constants themselves
(`C_cr ≥ C_{S'}`, `C̄_Z ≥ 3 C_{S'}`, `C^𝒦_E ≥ 2 C_{S'} + 2 C_ζ`, `C_c ≥ 1 + 2(1 + Ĉ) C_{S'}`, …)
are fields of `DressedRunConstants.IsInductiveChoice`.

## References

* [WL] `app:constants`(b), `app:conditions`, `eq:size-constant`, `eq:sup-constant`,
  `eq:generation-constant`, `eq:cluster-tail`, `eq:torus-comparison`, `lem:coefficients`,
  `thm:flat-part`, `prop:new-deviation`, `lem:cross-wrapping`(i).
* Supplement `S-prop:operation-groups`(iv).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The rates -/

/-- **The rates of the class at a given reserve** ([WL] `app:constants`(b)), those of
`DressedLoopConstants` (the reserve `ν`, the rates `c_att`, `c'_*`, the constants `c_𝖿`, `c_F`,
`β_d` of the space of the step, and `C_fam`, `C_□`), the rate `c_τ` of the small parameters
(`eq:class-parameters`) and the rates `ν_×`, `c^R_E`, `c_⋆` of the remainders
(`eq:step-remainder`).  The rates `c^T_E`, `c^Z` of the remainders are formulas in `ν` and the
block size (`clusterTailRate`, `torusRate`). -/
structure ClassRates (Λ : ℝ) extends DressedLoopConstants Λ where
  /-- `c_τ`. -/
  cτ : ℝ
  /-- `ν_×`. -/
  νx : ℝ
  /-- `c^R_E`. -/
  cER : ℝ
  /-- `c_⋆`. -/
  cstar : ℝ

/-- **The rates of constants of the class.** -/
def DressedRunConstants.rates {Λ A₁ p₀ : ℝ} (c : DressedRunConstants Λ A₁ p₀) : ClassRates Λ where
  toDressedLoopConstants := c.toDressedLoopConstants
  cτ := c.params.cτ
  νx := c.remainder.νx
  cER := c.remainder.cER
  cstar := c.remainder.cstar

/-- Rates compared in the order on thresholds. The choice `InductiveThresholds.toConstants`
takes their values from `InductiveThresholds.caps`. -/
inductive InductiveRate
  | catt | cmark | cf | cF | βd | cτ | νx | cER | cstar

/-- **The rate of a name.** -/
def ClassRates.rate {Λ : ℝ} (r : ClassRates Λ) : InductiveRate → ℝ
  | .catt => r.catt
  | .cmark => r.cmark
  | .cf => r.cf
  | .cF => r.cF
  | .βd => r.βd
  | .cτ => r.cτ
  | .νx => r.νx
  | .cER => r.cER
  | .cstar => r.cstar

/-- **The rate `c^T_E = ν/(128 M L)` of the cluster tails** ([WL] `eq:cluster-tail`), for the
reserve `ν`, the block size `M` and the blocking factor `L`. -/
def clusterTailRate (ν M L : ℝ) : ℝ :=
  ν / (128 * M * L)

/-- **The rate `c^Z = ν/(512 M)` of the comparison of two tori** ([WL] `eq:torus-comparison`). -/
def torusRate (ν M : ℝ) : ℝ :=
  ν / (512 * M)

theorem clusterTailRate_pos {ν M L : ℝ} (hν : 0 < ν) (hM : 0 < M) (hL : 0 < L) :
    0 < clusterTailRate ν M L :=
  div_pos hν (by positivity)

theorem torusRate_pos {ν M : ℝ} (hν : 0 < ν) (hM : 0 < M) : 0 < torusRate ν M :=
  div_pos hν (by positivity)

/-- **The constant `C_ζ = 2 C_{S'} (1 + 2/(e^{2 c^T_E} - 1))` of the corner coefficients** ([WL]
`lem:coefficients`), for the size constant `C_{S'}` and the rate `c^T_E`. -/
def cornerConstant (CS' cET : ℝ) : ℝ :=
  2 * CS' * (1 + 2 / (Real.exp (2 * cET) - 1))

theorem cornerConstant_nonneg {CS' cET : ℝ} (hS : 0 ≤ CS') (hc : 0 ≤ cET) :
    0 ≤ cornerConstant CS' cET := by
  have : 0 ≤ Real.exp (2 * cET) - 1 := by
    rw [sub_nonneg]
    exact Real.one_le_exp (by positivity)
  unfold cornerConstant
  positivity

theorem monotone_cornerConstant {cET : ℝ} (hc : 0 ≤ cET) :
    Monotone (cornerConstant · cET) := fun _ _ h ↦ by
  have : 0 ≤ Real.exp (2 * cET) - 1 := by
    rw [sub_nonneg]
    exact Real.one_le_exp (by positivity)
  dsimp only [cornerConstant]
  gcongr

/-! ### The amplitudes -/

/-- **The amplitudes of the class which grow with `c_𝒞`** ([WL] `app:constants`(b)), each bounded
below by a threshold (`InductiveThresholds.amplitude`).  The constants `C̄_Z = 3 C_{S'}` of
`eq:torus-comparison`, `C_ζ` of `lem:coefficients` and `C^𝒦_E = 2 C_{S'} + 2 C_ζ` of
`thm:flat-part` are formulas in `C_{S'}` and the rates, and have no threshold of their own. -/
inductive InductiveAmplitude
  /-- `C_α` of `prop:rooted-sums`, which gives `C_{S'}` by `eq:size-constant`. -/
  | sizeAlpha
  /-- `Ĉ` of `eq:generation-constant`, which gives `C_c` by `eq:sup-constant`. -/
  | generation
  /-- `C_new / C_{S'} = 4 C_g / c_an` of `prop:new-deviation`, which gives `C_χ = 2 C_new`. -/
  | newRatio
  /-- `C_𝐑` of Supplement `S-prop:operation-groups`(iv) can depend on the earlier input
  bounds. Choose it after those bounds and before `C^𝐑_cr ≥ 2 C_𝐑` and the operation remainders.
  Uniformity over earlier amplitudes would require independent bounds for both polymer sums in
  `S-eq:rooted-operation`. -/
  | operation
  /-- `C_lt` of `eq:scalar-bounds`. -/
  | localTerm
  /-- The constant `C` of the attached term `C ρ̂_k e^{-c_att d_k(𝔫)/M}` of `eq:insertion-bound`. -/
  | attached
  /-- The constant `C` of the marks term `C ρ_{t,k} 𝔪_k(𝔫)` of `eq:insertion-bound`. -/
  | mark
  /-- `C^R_E` of `prop:r-flat-part`. -/
  | rRemainder
  /-- `C^{𝐑×}_E` of `prop:r-flat-part`. -/
  | rCross
  /-- `C_τ` of `eq:class-parameters`. -/
  | tau
  /-- `C_ρ` of `eq:class-parameters`. -/
  | rho
  /-- `C_t` of `eq:class-parameters`. -/
  | rhoT
  /-- The constant of `ρ̂_k = C ρ_k` (`def:dressed-loop`(ii)). -/
  | rhoHat
  /-- The constant of `τ̂_k² = max(τ_k², C ρ̂_k)` (`eq:scalar-bounds`). -/
  | tauHat

/-! ### The thresholds -/

/-- **Thresholds of the constants of the class at the reserve `ν`** ([WL] `app:constants`(b),
`app:conditions`). The rates `caps` give the values for `toConstants` and serve as upper bounds
in the comparison. There are lower bounds on `C_fam` and `C_□`, and for
each amplitude `a` a lower bound `amplitude a r` as a function of the rates `r`, nondecreasing in
`c_𝒞`.  The caps form rates of the class with the reserve `ν`, and satisfy the relations
`ν_× ≤ min(ν_e, ν/(2u_⋆))`, `c_att ≤ min(ν_e/8, ν/(14 C_box u_⋆))` and `c'_* ≤ ν_e/4`
of `app:constants`(b). [WL] fixes `ν` with `Λ_*` before choosing the word rate and block. -/
structure InductiveThresholds (Λ ν : ℝ) where
  /-- The caps on the rates, and the lower bounds `C_fam`, `C_□`. -/
  caps : ClassRates Λ
  ν_eq : caps.ν = ν
  cτ_pos : 0 < caps.cτ
  νx_pos : 0 < caps.νx
  cER_pos : 0 < caps.cER
  cstar_pos : 0 < caps.cstar
  νx_le : caps.νx ≤ extentRate ν Λ
  νx_le_unit : caps.νx ≤ ν / (2 * unitConstant Λ)
  catt_le_unit : caps.catt ≤ ν / (14 * boxConstant * unitConstant Λ)
  /-- The threshold of each amplitude, as a function of the rates, nondecreasing in `c_𝒞`. -/
  amplitude : InductiveAmplitude → ClassRates Λ → ℝ →o ℝ

namespace InductiveThresholds

variable {Λ ν : ℝ}

theorem ν_pos (T : InductiveThresholds Λ ν) : 0 < ν :=
  T.ν_eq ▸ T.caps.ν_pos

/-- **The order of the thresholds**: `T ≤ T'` if `T'` asks more: its caps on the rates are at most
those of `T`, and its lower bounds on `C_fam`, `C_□` and its thresholds of the amplitudes are at
least those of `T`. -/
structure Le (T T' : InductiveThresholds Λ ν) : Prop where
  rate_le : ∀ i, T'.caps.rate i ≤ T.caps.rate i
  Cfam_le : T.caps.Cfam ≤ T'.caps.Cfam
  Cblock_le : T.caps.Cblock ≤ T'.caps.Cblock
  amplitude_le : T.amplitude ≤ T'.amplitude

instance : Preorder (InductiveThresholds Λ ν) where
  le := Le
  le_refl _ :=
    { rate_le _ := le_rfl, Cfam_le := le_rfl, Cblock_le := le_rfl, amplitude_le := le_rfl }
  le_trans _ _ _ h h' :=
    { rate_le i := (h'.rate_le i).trans (h.rate_le i), Cfam_le := h.Cfam_le.trans h'.Cfam_le,
      Cblock_le := h.Cblock_le.trans h'.Cblock_le,
      amplitude_le := h.amplitude_le.trans h'.amplitude_le }

/-- **The common refinement of two thresholds at the same reserve**: the smaller caps, the larger
lower bounds and the larger thresholds of the amplitudes. -/
instance : Max (InductiveThresholds Λ ν) where
  max T T' :=
    { caps :=
        { T.caps with
          catt := min T.caps.catt T'.caps.catt
          catt_pos := lt_min T.caps.catt_pos T'.caps.catt_pos
          catt_le := (min_le_left _ _).trans T.caps.catt_le
          cmark := min T.caps.cmark T'.caps.cmark
          cmark_pos := lt_min T.caps.cmark_pos T'.caps.cmark_pos
          cmark_le := (min_le_left _ _).trans T.caps.cmark_le
          cf := min T.caps.cf T'.caps.cf
          cf_pos := lt_min T.caps.cf_pos T'.caps.cf_pos
          cF := min T.caps.cF T'.caps.cF
          cF_pos := lt_min T.caps.cF_pos T'.caps.cF_pos
          cF_le_one := (min_le_left _ _).trans T.caps.cF_le_one
          βd := min T.caps.βd T'.caps.βd
          βd_pos := lt_min T.caps.βd_pos T'.caps.βd_pos
          βd_lt_one := (min_le_left _ _).trans_lt T.caps.βd_lt_one
          Cfam := max T.caps.Cfam T'.caps.Cfam
          Cfam_nonneg := T.caps.Cfam_nonneg.trans (le_max_left _ _)
          Cblock := max T.caps.Cblock T'.caps.Cblock
          Cblock_nonneg := T.caps.Cblock_nonneg.trans (le_max_left _ _)
          cτ := min T.caps.cτ T'.caps.cτ
          νx := min T.caps.νx T'.caps.νx
          cER := min T.caps.cER T'.caps.cER
          cstar := min T.caps.cstar T'.caps.cstar }
      ν_eq := T.ν_eq
      cτ_pos := lt_min T.cτ_pos T'.cτ_pos
      νx_pos := lt_min T.νx_pos T'.νx_pos
      cER_pos := lt_min T.cER_pos T'.cER_pos
      cstar_pos := lt_min T.cstar_pos T'.cstar_pos
      νx_le := (min_le_left _ _).trans T.νx_le
      νx_le_unit := (min_le_left _ _).trans T.νx_le_unit
      catt_le_unit := (min_le_left _ _).trans T.catt_le_unit
      amplitude := T.amplitude ⊔ T'.amplitude }

theorem le_sup_left (T T' : InductiveThresholds Λ ν) : T ≤ T ⊔ T' :=
  { rate_le i := by cases i <;> exact min_le_left _ _
    Cfam_le := le_max_left _ _
    Cblock_le := le_max_left _ _
    amplitude_le := (_root_.le_sup_left : T.amplitude ≤ T.amplitude ⊔ T'.amplitude) }

theorem le_sup_right (T T' : InductiveThresholds Λ ν) : T' ≤ T ⊔ T' :=
  { rate_le i := by cases i <;> exact min_le_right _ _
    Cfam_le := le_max_right _ _
    Cblock_le := le_max_right _ _
    amplitude_le := (_root_.le_sup_right : T'.amplitude ≤ T.amplitude ⊔ T'.amplitude) }

end InductiveThresholds

/-! ### Constants which meet the thresholds -/

/-- **The production constant grows with `C_α`** ([WL] `eq:size-constant`), for `ν ≥ 0`. -/
theorem monotone_productionConstant {ν : ℝ} (β₀ : ℝ) (hν : 0 ≤ ν) :
    Monotone (productionConstant ν β₀) := fun _ _ h ↦ by
  unfold productionConstant
  have : 0 ≤ (1 + β₀) ^ 6 := by positivity
  gcongr

namespace DressedRunConstants

variable {Λ A₁ p₀ ν : ℝ}

/-- **Constants of the class meet thresholds at `c_𝒞 = x`** ([WL] `app:constants`(b), in its
order), for the constant `β₀`, the block size `M` and the blocking factor `L` of the construction:
* the reserve is `ν`, the rates `c^T_E = ν/(128 M L)` (`eq:cluster-tail`) and `c^Z = ν/(512 M)`
  (`eq:torus-comparison`) are those of `ν`, the other rates are at most their caps (so that
  `ν_× ≤ ν/(2 u_⋆)` and `c_att ≤ ν/(14 C_box u_⋆)`), and `C_fam`, `C_□` are
  at least their lower bounds;
* the constants of the small parameters (`eq:class-parameters`), `C_lt`, and the constants of the
  attached and the marks terms of `eq:insertion-bound` are at least their thresholds;
* `C_{S'} ≥ (6 e^{2ν}/ν)(1 + β₀)⁶ C_α` (`eq:size-constant`), `C_cr ≥ C_{S'}`,
  `C̄_Z ≥ 3 C_{S'}` (`eq:torus-comparison`), `C^𝒦_E ≥ 2 C_{S'} + 2 C_ζ` with
  `C_ζ = 2 C_{S'} (1 + 2/(e^{2 c^T_E} - 1))` (`lem:coefficients`, `thm:flat-part`),
  `C_c ≥ 1 + 2(1 + Ĉ) C_{S'}` (`eq:sup-constant`) and `C_χ ≥ 2 C_new = 2 (4 C_g/c_an) C_{S'}`
  (`prop:new-deviation`, after `eq:new-tail`), all with the `C_{S'}` of the constants;
* `C^𝐑_cr ≥ 2 C_𝐑` (Supplement `S-prop:operation-groups`(iv), `lem:cross-wrapping`(i)), and
  `C^R_E`, `C^{𝐑×}_E` are at least their thresholds (`prop:r-flat-part`).

The amplitude bounds are evaluated at the rates of the constants. This comparison alone gives
no transfer of the inductive step to a different family of rates or amplitudes. -/
structure IsInductiveChoice (c : DressedRunConstants Λ A₁ p₀) (β₀ M L : ℝ)
    (T : InductiveThresholds Λ ν) (x : ℝ) : Prop where
  ν_eq : c.ν = ν
  rate_le : ∀ i, c.rates.rate i ≤ T.caps.rate i
  cET_eq : c.remainder.cET = clusterTailRate ν M L
  cZ_eq : c.remainder.cZ = torusRate ν M
  Cfam_le : T.caps.Cfam ≤ c.Cfam
  Cblock_le : T.caps.Cblock ≤ c.Cblock
  Cτ_le : T.amplitude .tau c.rates x ≤ c.params.Cτ
  Cρ_le : T.amplitude .rho c.rates x ≤ c.params.Cρ
  Ct_le : T.amplitude .rhoT c.rates x ≤ c.params.Ct
  Cρhat_le : T.amplitude .rhoHat c.rates x ≤ c.params.Cρhat
  Cτhat_le : T.amplitude .tauHat c.rates x ≤ c.params.Cτhat
  Clt_le : T.amplitude .localTerm c.rates x ≤ c.Clt
  Catt_le : T.amplitude .attached c.rates x ≤ c.Catt
  Cmark_le : T.amplitude .mark c.rates x ≤ c.Cmark
  productionConstant_le : productionConstant ν β₀ (T.amplitude .sizeAlpha c.rates x) ≤ c.CS'
  CS'_le_Ccr : c.CS' ≤ c.remainder.Ccr
  CZ_le : 3 * c.CS' ≤ c.remainder.CZ
  CEK_le : 2 * c.CS' + 2 * cornerConstant c.CS' (clusterTailRate ν M L) ≤ c.remainder.CEK
  Cc_le : 1 + 2 * (1 + T.amplitude .generation c.rates x) * c.CS' ≤ c.Cc
  Cχ_le : 2 * T.amplitude .newRatio c.rates x * c.CS' ≤ c.Cχ
  CRcr_le : 2 * T.amplitude .operation c.rates x ≤ c.CRcr
  CER_le : T.amplitude .rRemainder c.rates x ≤ c.remainder.CER
  CERx_le : T.amplitude .rCross c.rates x ≤ c.remainder.CERx

namespace IsInductiveChoice

variable {c : DressedRunConstants Λ A₁ p₀} {β₀ M L x : ℝ} {T : InductiveThresholds Λ ν}

/-- `ν_× ≤ ν/(2 u_⋆)` ([WL] `app:constants`(b), upstream issue #111). -/
theorem νx_le_unit (h : c.IsInductiveChoice β₀ M L T x) :
    c.remainder.νx ≤ c.ν / (2 * unitConstant Λ) :=
  h.ν_eq ▸ (h.rate_le .νx).trans T.νx_le_unit

/-- `c_att ≤ ν/(14 C_box u_⋆)` ([WL] `app:constants`(b), upstream issue #111). -/
theorem catt_le_unit (h : c.IsInductiveChoice β₀ M L T x) :
    c.catt ≤ c.ν / (14 * boxConstant * unitConstant Λ) :=
  h.ν_eq ▸ (h.rate_le .catt).trans T.catt_le_unit

/-- **Constants which meet larger thresholds meet smaller ones.** -/
theorem anti {T' : InductiveThresholds Λ ν} (hT : T ≤ T') (h : c.IsInductiveChoice β₀ M L T' x) :
    c.IsInductiveChoice β₀ M L T x where
  ν_eq := h.ν_eq
  rate_le i := (h.rate_le i).trans (hT.rate_le i)
  cET_eq := h.cET_eq
  cZ_eq := h.cZ_eq
  Cfam_le := hT.Cfam_le.trans h.Cfam_le
  Cblock_le := hT.Cblock_le.trans h.Cblock_le
  Cτ_le := (hT.amplitude_le _ _ x).trans h.Cτ_le
  Cρ_le := (hT.amplitude_le _ _ x).trans h.Cρ_le
  Ct_le := (hT.amplitude_le _ _ x).trans h.Ct_le
  Cρhat_le := (hT.amplitude_le _ _ x).trans h.Cρhat_le
  Cτhat_le := (hT.amplitude_le _ _ x).trans h.Cτhat_le
  Clt_le := (hT.amplitude_le _ _ x).trans h.Clt_le
  Catt_le := (hT.amplitude_le _ _ x).trans h.Catt_le
  Cmark_le := (hT.amplitude_le _ _ x).trans h.Cmark_le
  productionConstant_le :=
    (monotone_productionConstant β₀ T.ν_pos.le (hT.amplitude_le _ _ x)).trans
      h.productionConstant_le
  CS'_le_Ccr := h.CS'_le_Ccr
  CZ_le := h.CZ_le
  CEK_le := h.CEK_le
  Cc_le := by
    have := hT.amplitude_le .generation c.rates x
    have := c.CS'_nonneg
    exact le_trans (by gcongr) h.Cc_le
  Cχ_le := by
    have := hT.amplitude_le .newRatio c.rates x
    have := c.CS'_nonneg
    exact le_trans (by gcongr) h.Cχ_le
  CRcr_le := le_trans (by gcongr; exact hT.amplitude_le .operation c.rates x) h.CRcr_le
  CER_le := (hT.amplitude_le _ _ x).trans h.CER_le
  CERx_le := (hT.amplitude_le _ _ x).trans h.CERx_le

end IsInductiveChoice

end DressedRunConstants

namespace InductiveThresholds

variable {Λ ν : ℝ} (T : InductiveThresholds Λ ν)

/-- **The threshold of an amplitude at the caps**, made nonnegative: `max(T_a(caps, x), 0)`. -/
def amplitudeAt (a : InductiveAmplitude) (x : ℝ) : ℝ :=
  max (T.amplitude a T.caps x) 0

theorem amplitudeAt_nonneg (a : InductiveAmplitude) (x : ℝ) : 0 ≤ T.amplitudeAt a x :=
  le_max_right _ _

theorem le_amplitudeAt (a : InductiveAmplitude) (x : ℝ) :
    T.amplitude a T.caps x ≤ T.amplitudeAt a x :=
  le_max_left _ _

theorem monotone_amplitudeAt (a : InductiveAmplitude) : Monotone (T.amplitudeAt a) :=
  fun _ _ h ↦ max_le_max ((T.amplitude a T.caps).monotone h) le_rfl

/-- **The production constant of the thresholds** `C_{S'} = (6 e^{2ν}/ν)(1 + β₀)⁶ C_α`
([WL] `eq:size-constant`), at the threshold of `C_α` made nonnegative. -/
def productionAt (β₀ x : ℝ) : ℝ :=
  productionConstant ν β₀ (T.amplitudeAt .sizeAlpha x)

theorem productionAt_nonneg (β₀ x : ℝ) : 0 ≤ T.productionAt β₀ x :=
  productionConstant_nonneg β₀ T.ν_pos.le (T.amplitudeAt_nonneg _ x)

theorem monotone_productionAt (β₀ : ℝ) : Monotone (T.productionAt β₀) :=
  (monotone_productionConstant β₀ T.ν_pos.le).comp (T.monotone_amplitudeAt _)

variable {A₁ p₀ M L : ℝ}

/-- **The constants which meet the thresholds** ([WL] `app:constants`(b)), for the block size
`M > 0` and the blocking factor `L > 0`: the reserve is `ν`, the rates are the caps and those of
`ν`, and every amplitude is its threshold at the caps made nonnegative, or the formula of
`app:constants`(b) in the constants before it (`C_{S'}` by `eq:size-constant`, `C_cr = C_{S'}`,
`C̄_Z = 3 C_{S'}`, `C^𝒦_E = 2 C_{S'} + 2 C_ζ`, `C_c = 1 + 2(1 + Ĉ) C_{S'}`,
`C_χ = 2 (4 C_g/c_an) C_{S'}`, `C^𝐑_cr = 2 C_𝐑`). -/
def toConstants (β₀ : ℝ) (hM : 0 < M) (hL : 0 < L) (x : ℝ) : DressedRunConstants Λ A₁ p₀ where
  toDressedLoopConstants := T.caps.toDressedLoopConstants
  params :=
    { Cτ := T.amplitudeAt .tau x
      cτ := T.caps.cτ
      Cρ := T.amplitudeAt .rho x
      Ct := T.amplitudeAt .rhoT x
      Cρhat := T.amplitudeAt .rhoHat x
      Cτhat := T.amplitudeAt .tauHat x
      Cτ_nonneg := T.amplitudeAt_nonneg _ x
      cτ_pos := T.cτ_pos
      Cρ_nonneg := T.amplitudeAt_nonneg _ x
      Ct_nonneg := T.amplitudeAt_nonneg _ x
      Cρhat_nonneg := T.amplitudeAt_nonneg _ x
      Cτhat_nonneg := T.amplitudeAt_nonneg _ x }
  remainder :=
    { CEK := 2 * T.productionAt β₀ x +
        2 * cornerConstant (T.productionAt β₀ x) (clusterTailRate ν M L)
      cET := clusterTailRate ν M L
      CZ := 3 * T.productionAt β₀ x
      cZ := torusRate ν M
      Ccr := T.productionAt β₀ x
      νx := T.caps.νx
      CER := T.amplitudeAt .rRemainder x
      cER := T.caps.cER
      CERx := T.amplitudeAt .rCross x
      cstar := T.caps.cstar
      CEK_nonneg := add_nonneg (mul_nonneg zero_le_two (T.productionAt_nonneg β₀ x))
        (mul_nonneg zero_le_two (cornerConstant_nonneg (T.productionAt_nonneg β₀ x)
          (clusterTailRate_pos T.ν_pos hM hL).le))
      CZ_nonneg := mul_nonneg zero_le_three (T.productionAt_nonneg β₀ x)
      Ccr_nonneg := T.productionAt_nonneg β₀ x
      CER_nonneg := T.amplitudeAt_nonneg _ x
      CERx_nonneg := T.amplitudeAt_nonneg _ x
      cET_pos := clusterTailRate_pos T.ν_pos hM hL
      cZ_pos := torusRate_pos T.ν_pos hM
      νx_pos := T.νx_pos
      cER_pos := T.cER_pos
      cstar_pos := T.cstar_pos }
  νx_le := by rw [T.ν_eq]; exact T.νx_le
  Clt := T.amplitudeAt .localTerm x
  Clt_nonneg := T.amplitudeAt_nonneg _ x
  Cχ := 2 * T.amplitudeAt .newRatio x * T.productionAt β₀ x
  Cχ_nonneg :=
    mul_nonneg (mul_nonneg zero_le_two (T.amplitudeAt_nonneg _ x)) (T.productionAt_nonneg β₀ x)
  Catt := T.amplitudeAt .attached x
  Catt_nonneg := T.amplitudeAt_nonneg _ x
  Cmark := T.amplitudeAt .mark x
  Cmark_nonneg := T.amplitudeAt_nonneg _ x
  CS' := T.productionAt β₀ x
  CS'_nonneg := T.productionAt_nonneg β₀ x
  CRcr := 2 * T.amplitudeAt .operation x
  CRcr_nonneg := by have := T.amplitudeAt_nonneg .operation x; positivity
  Cc := 1 + 2 * (1 + T.amplitudeAt .generation x) * T.productionAt β₀ x
  Cc_nonneg := by
    have := T.productionAt_nonneg β₀ x
    have := T.amplitudeAt_nonneg .generation x
    positivity

/-- **The constants of `toConstants` meet the thresholds.** -/
theorem isInductiveChoice_toConstants (β₀ : ℝ) (hM : 0 < M) (hL : 0 < L) (x : ℝ) :
    (T.toConstants β₀ hM hL x : DressedRunConstants Λ A₁ p₀).IsInductiveChoice β₀ M L T x where
  ν_eq := T.ν_eq
  rate_le _ := le_rfl
  cET_eq := rfl
  cZ_eq := rfl
  Cfam_le := le_rfl
  Cblock_le := le_rfl
  Cτ_le := T.le_amplitudeAt _ x
  Cρ_le := T.le_amplitudeAt _ x
  Ct_le := T.le_amplitudeAt _ x
  Cρhat_le := T.le_amplitudeAt _ x
  Cτhat_le := T.le_amplitudeAt _ x
  Clt_le := T.le_amplitudeAt _ x
  Catt_le := T.le_amplitudeAt _ x
  Cmark_le := T.le_amplitudeAt _ x
  productionConstant_le := monotone_productionConstant β₀ T.ν_pos.le (T.le_amplitudeAt _ x)
  CS'_le_Ccr := le_rfl
  CZ_le := le_rfl
  CEK_le := le_rfl
  Cc_le := add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (T.le_amplitudeAt _ x)) zero_le_two) (T.productionAt_nonneg β₀ x))
  Cχ_le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (T.le_amplitudeAt _ x)
    zero_le_two) (T.productionAt_nonneg β₀ x)
  CRcr_le := mul_le_mul_of_nonneg_left (T.le_amplitudeAt _ x) zero_le_two
  CER_le := T.le_amplitudeAt _ x
  CERx_le := T.le_amplitudeAt _ x

/-- **The constants of `toConstants` are nondecreasing in `c_𝒞`** ([WL] `app:constants`(b):
"nondecreasing functions of `c_𝒞`"), for the order `DressedRunConstants.AmplitudeLE`: the rates do
not depend on `c_𝒞`, and the amplitudes grow with their thresholds. -/
theorem monotone_toConstants (β₀ : ℝ) (hM : 0 < M) (hL : 0 < L) :
    Monotone (T.toConstants β₀ hM hL : ℝ → DressedRunConstants Λ A₁ p₀) := fun x y hxy ↦ by
  have hS := T.monotone_productionAt β₀ hxy
  have hS0 := T.productionAt_nonneg β₀ x
  have hA (a) := T.monotone_amplitudeAt a hxy
  have hζ := monotone_cornerConstant (clusterTailRate_pos T.ν_pos hM hL).le hS
  exact
    { toDressedLoopConstants_eq := rfl
      params_le :=
        { cτ_eq := rfl, Cτ_le := hA _, Cρ_le := hA _, Ct_le := hA _, Cρhat_le := hA _,
          Cτhat_le := hA _ }
      remainder_le :=
        { cET_eq := rfl, cZ_eq := rfl, νx_eq := rfl, cER_eq := rfl, cstar_eq := rfl,
          CEK_le := add_le_add (mul_le_mul_of_nonneg_left hS zero_le_two)
            (mul_le_mul_of_nonneg_left hζ zero_le_two)
          CZ_le := mul_le_mul_of_nonneg_left hS zero_le_three, Ccr_le := hS, CER_le := hA _,
          CERx_le := hA _ }
      Clt_le := hA _
      Cχ_le := mul_le_mul (mul_le_mul_of_nonneg_left (hA _) zero_le_two) hS hS0
        (mul_nonneg zero_le_two (T.amplitudeAt_nonneg _ y))
      Catt_le := hA _
      Cmark_le := hA _
      CS'_le := hS
      CRcr_le := mul_le_mul_of_nonneg_left (hA _) zero_le_two
      Cc_le := add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hA _))
        zero_le_two) hS hS0
        (mul_nonneg zero_le_two (add_nonneg zero_le_one (T.amplitudeAt_nonneg _ y)))) }

end InductiveThresholds

end CoreLean.WilsonLoop
