module

public import CoreLean.WilsonLoop.Core.BoundaryFieldThird
public import CoreLean.WilsonLoop.Core.ChainSecondFrame

/-!
# The bounds of the field which removes the first configuration near the hole

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `prop:second-configuration`(i) and "The
transformation, the field, and the function" in its proof: the form
`𝒜° = -θ_∂ Ad_v⁻¹𝔞` vanishes at a distance of more than `8M_c a_h` from `𝒲₂`, and within this
distance `N(𝒜°; x) + [𝒜°]_β(x) ≤ C₂₈ (a_h/a_n) ς` in the unit `a_h`, which is the unit of the old
sequence there.

## Main statements

* `IsBoxFrame.innerForm_le`: the two bounds in one box.
* `Label.AreSmallOld.exists_treatedBox_of_mem_siteNbhd`,
  `Label.AreSmallOld.mem_treatedBox_of_dinf_le`, `Label.AreSmallOld.sc_chainOldSeq_eq`: next to `𝒲₂`
  the sites lie in the box, and those outside `𝒲₁` in the layer `h` of the old sequence.
* `Label.AreSmallOld.IsFirstFrame.innerForm_le`: `prop:second-configuration`(i), in the norms of the
  second link.

## References

* Core, `prop:second-configuration`(i), `eq:box-frame-field`, `eq:box-frame-holder`,
  `eq:second-objects`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa LatticePaths SmallFieldBlocks Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### One box -/

section Box

variable {S : Scales} {G : GaugeGroup N} {n h eMc : ℕ} {β β' t q : ℝ}
  {Λ W : Finset (Site S.size)} {U : Config N S.size} {θ : Site S.size → ℝ}
  {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A Y B 𝔞 : Form1 N S.size} {x : Site S.size}

/-- **The bounds of `𝒜°` in a box** (Core, `prop:second-configuration`(i)), at a site `x` whose
neighbourhood of radius `a_h` consists of inner sites of the box: `N(𝒜°; x) ≤ 24 (q + t) a_h/a_n`
and `[𝒜°]_β(x) ≤ 1300 (q + t) a_h/a_n` in the unit `a_h`, if `N(𝔶₃; ·)` and `N(𝐒₀; ·)` are at most
`q` in the unit `a_n` in this neighbourhood and the first differences have the modulus
`q (|z - x|₁/a_n)^{β'}` at `x`. -/
theorem IsBoxFrame.innerForm_le (hF : IsBoxFrame S G n β' t Λ U v A) (hU : IsGField G U)
    (hv : ∀ x, v x ∈ G.carrier) (hθ : IsHoleCutoff S eMc h W θ) (hh : h ≤ n) (hβ₀ : 0 ≤ β)
    (hβ : β ≤ β') (hβ' : β' ≤ 1)
    (h𝔞 : ∀ b ∈ bondsIn Λ, 𝔞 b.1 b.2 = frameForm S v Y B A b.1 b.2)
    (hx : ∀ p, dinf x p ≤ S.L ^ h → IsInnerSite Λ p) (ht : 0 ≤ t)
    (hN : ∀ p, dinf x p ≤ S.L ^ h →
      unitNorm U Y (S.spacing n) p ≤ q ∧ unitNorm U B (S.spacing n) p ≤ q)
    (hH : ∀ z γ, IsShortest x z γ → d1 x z ≤ S.L ^ h →
      S.spacing n ^ 2 * gradIncrement U Y x z γ ≤ q * ((d1 x z : ℝ) / S.L ^ n) ^ β' ∧
        S.spacing n ^ 2 * gradIncrement U B x z γ ≤ q * ((d1 x z : ℝ) / S.L ^ n) ^ β')
    (hq : q + t ≤ 1 / 2048) :
    unitNorm U (innerForm θ v 𝔞) (S.spacing h) x ≤
        24 * (q + t) * (S.spacing h / S.spacing n) ∧
      ∀ z γ, IsShortest x z γ → d1 x z ≤ S.L ^ h →
        S.spacing h ^ 2 * gradIncrement U (innerForm θ v 𝔞) x z γ ≤
          1300 * (q + t) * (S.spacing h / S.spacing n) * ((d1 x z : ℝ) / S.L ^ h) ^ β := by
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hn := S.spacing_pos n
  have hh₀ := S.spacing_pos h
  have hhn := S.spacing_monotone hh
  have h₀n : S.spacing 0 ≤ S.spacing n := S.spacing_monotone n.zero_le
  have hx₀ : dinf x x ≤ S.L ^ h := by simp
  have hq₀ : 0 ≤ q := (unitNorm_nonneg hn.le).trans (hN x hx₀).1
  have heq : ∀ b ∈ bondsIn Λ, innerForm θ v 𝔞 b.1 b.2 =
      innerForm θ v (frameForm S v Y B A) b.1 b.2 := fun b hb ↦ by
    rw [innerForm, h𝔞 b hb, innerForm]
  have hd {z} (hz : d1 x z ≤ S.L ^ h) {p} (hp : d1 x p ≤ d1 x z) : dinf x p ≤ S.L ^ h :=
    (dinf_le_d1 x p).trans (hp.trans hz)
  have hm (p) (hp : dinf x p ≤ S.L ^ h) :
      unitNorm (U.gauge v) (frameForm S v Y B A) (S.spacing n) p ≤ 8 * (q + t) := by
    obtain ⟨h₁, h₂⟩ := hN p hp
    refine (unitNorm_frameForm_le hU hv h₀n (fun μ ↦ hF.gauge_eq (μ, p) (hx p hp μ).1)
      (hF.unitNorm_le p (hx p hp)) (by linarith)).trans (by linarith)
  refine ⟨?_, fun z γ hγ hz ↦ ?_⟩
  · rw [unitNorm_congr_of_isInnerSite heq (hx x hx₀)]
    exact (unitNorm_innerForm_le hθ hhn (hv x) (hm x hx₀)).trans_eq (by ring)
  have hzi := hx z ((dinf_le_d1 x z).trans hz)
  rw [gradIncrement_congr_of_isInnerSite heq (hx x hx₀) hzi]
  have hzn : d1 x z ≤ S.L ^ n := hz.trans (Nat.pow_le_pow_right S.L_pos hh)
  set d : ℝ := ((d1 x z : ℕ) : ℝ) with hdd
  have hd₀ : 0 ≤ d := Nat.cast_nonneg _
  have hdh : d / S.L ^ h ≤ 1 := by
    rw [div_le_one (by positivity), hdd]; exact_mod_cast hz
  have hdn : d / S.L ^ n ≤ d / S.L ^ h := by gcongr; exact_mod_cast S.L_pos
  have hsp (j) : S.spacing 0 * d / S.spacing j = d / S.L ^ j := by
    have h := S.spacing_div_spacing 0 j
    rw [mul_comm, mul_div_assoc, h]
    simp [div_eq_mul_inv, zpow_neg]
  have pow {u : ℝ} {κ : ℝ} (hu₀ : 0 ≤ u) (hu : u ≤ 1) (hκ₀ : 0 ≤ κ) (hκ : κ ≤ 1) : u ≤ u ^ κ := by
    rcases hu₀.eq_or_lt with rfl | hu₀
    · positivity
    · exact (Real.rpow_one u).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hu₀ hu hκ)
  have hω : (d / S.L ^ n) ^ β' ≤ (d / S.L ^ h) ^ β := by
    refine (Real.rpow_le_rpow (by positivity) hdn (hβ₀.trans hβ)).trans ?_
    rcases (by positivity : 0 ≤ d / S.L ^ h).eq_or_lt with h₀ | h₀
    · rw [← h₀]
      rcases hβ₀.eq_or_lt with rfl | hβ₀
      · exact (Real.rpow_zero _).symm ▸ Real.zero_rpow_le_one _
      · rw [Real.zero_rpow (hβ₀.trans_le hβ).ne', Real.zero_rpow hβ₀.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge h₀ hdh hβ
  have hω₀ : 0 ≤ (d / S.L ^ h) ^ β := by positivity
  obtain ⟨iY, iB⟩ := hH z γ hγ hz
  have key := sq_mul_gradIncrement_frameForm_le hU hv h₀n hγ
    (fun p hp μ ↦ hF.gauge_eq (μ, p) (hx p (hd hz hp) μ).1)
    (fun p hp ↦ hF.unitNorm_le p (hx p (hd hz hp))) (m := 2 * (q + t)) (fun p hp ↦ by
      obtain ⟨h₁, h₂⟩ := hN p (hd hz hp)
      linarith) (by linarith) (ω := (d / S.L ^ n) ^ β')
    ((hsp n).trans_le (pow (by positivity) (hdn.trans hdh) (hβ₀.trans hβ) hβ')) iY iB
    (hF.gradIncrement_le x z γ (hx x hx₀) hzi hγ hzn)
  refine (sq_mul_gradIncrement_innerForm_le hU hv hθ hhn hγ
    fun p hp ↦ hm p (hd hz hp)).trans ?_
  rw [hsp h]
  have h₁ : (400 * (q + q + t) + 200 * (2 * (q + t))) * (d / S.L ^ n) ^ β' ≤
      1200 * (q + t) * (d / S.L ^ h) ^ β :=
    mul_le_mul (by linarith) hω (by positivity) (by positivity)
  have h₂ : 3 * (8 * (q + t)) * (d / S.L ^ h) ≤ 24 * (q + t) * (d / S.L ^ h) ^ β := by
    have := mul_le_mul_of_nonneg_left (pow (by positivity) hdh hβ₀ (hβ.trans hβ'))
      (by positivity : 0 ≤ 24 * (q + t))
    linarith
  have h₃ : 0 ≤ (q + t) * (d / S.L ^ h) ^ β := by positivity
  calc _ ≤ S.spacing h / S.spacing n * (1300 * (q + t) * (d / S.L ^ h) ^ β) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end Box

/-! ### The sites near the hole -/

/-- The width `16 M_c a_h` is smaller than the width of a layer of the cubes around the old
region. -/
theorem Label.sixteen_mul_le_chainWidth {C : CubeSystem} {n : ℕ} {P : OperationParams}
    (hL : 28 ≤ C.L) {eMc : ℕ} (heMc : eMc + 2 ≤ C.eM) :
    16 * C.L ^ eMc * C.L ^ P.oldOrder n ≤ Label.chainWidth C n P := by
  have hL₀ := C.L_pos
  have h₁ : 16 * C.L ^ eMc ≤ C.M := by
    calc 16 * C.L ^ eMc ≤ C.L * C.L * C.L ^ eMc := by gcongr; nlinarith
      _ = C.L ^ (eMc + 2) := by ring
      _ ≤ C.M := Nat.pow_le_pow_right hL₀ heMc
  have hR : 0 < C.R (P.oldOrder n + 1) := by unfold CubeSystem.R; positivity
  calc _ ≤ C.M * 1 * C.L ^ (P.oldOrder n + 1) := by rw [mul_one]; gcongr; omega
    _ ≤ _ := by unfold Label.chainWidth; gcongr; exact hR

namespace Label.AreSmallOld

section Region

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) {eMc : ℕ}
include h𝒳

/-- **A neighbourhood of `𝒲₂` lies in the boxes** (Core, the proofs of `prop:second-configuration`
and `lem:second-pair-frame`): for a site `p` within `r` of `𝒲₂` there is a component `X` whose box
contains every site `z` with `r + |z - p|_∞ ≤ 12M_c a_h`; and `z ∈ 𝒲₃`. -/
theorem exists_treatedBox_of_mem_siteNbhd (hL : 28 ≤ C.L) (heMc : eMc + 2 ≤ C.eM) {p : Site C.size}
    {r : ℕ} (hp : p ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) r) :
    ∃ X ∈ 𝒳, ∀ z, r + dinf p z ≤ 12 * (C.L ^ eMc * C.L ^ P.oldOrder n) →
      z ∈ ℓ.treatedBox P X ∧ z ∈ ℓ.chainNbhd P 𝒳 3 := by
  obtain ⟨w, hw, hpw⟩ := mem_siteNbhd.1 hp
  obtain ⟨X, hX, hwX⟩ := mem_chainNbhd.1 hw
  have hw' := sixteen_mul_le_chainWidth (n := n) (P := P) hL heMc
  have h₀ : 0 < C.L ^ eMc * C.L ^ P.oldOrder n := mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  rw [mul_assoc] at hw'
  rw [dinf_comm] at hpw
  refine ⟨X, hX, fun z hz ↦ ?_⟩
  have hwz := dinf_triangle w p z
  have hzX : z ∈ ℓ.oldNbhd X (P.oldOrder n) 3 := by
    by_contra h
    have := distGE_oldNbhd (ℓ := ℓ) (X := X) (h𝒳 X hX).oldOrder_lt 2 1 w hwX z (mem_compl.2 h)
    rw [one_mul] at this
    change chainWidth C n P ≤ _ at this
    omega
  have h₁ := (h𝒳 X hX).isActive.oldOrder_lt_baseOrder
  have h₂ := (h𝒳 X hX).isActive.baseOrder_add_one_lt
  exact ⟨oldNbhd_mono (by norm_num) ((h𝒳 X hX).oldNbhd_subset_oldNbhd le_rfl h₁ (by omega)
    (by norm_num) hzX), mem_chainNbhd.2 ⟨X, hX, hzX⟩⟩

/-- The component of `exists_treatedBox_of_mem_siteNbhd` is `X`, if `p` is a site of the box of
`X`. -/
theorem mem_treatedBox_of_add_dinf_le (hL : 28 ≤ C.L) (heMc : eMc + 2 ≤ C.eM)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) {p z : Site C.size} {r : ℕ}
    (hpX : p ∈ ℓ.treatedBox P X) (hp : p ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) r)
    (hz : r + dinf p z ≤ 12 * (C.L ^ eMc * C.L ^ P.oldOrder n)) :
    z ∈ ℓ.treatedBox P X ∧ z ∈ ℓ.chainNbhd P 𝒳 3 := by
  obtain ⟨X', hX', h⟩ := h𝒳.exists_treatedBox_of_mem_siteNbhd hL heMc hp
  obtain rfl : X = X' := by
    by_contra hne
    exact disjoint_left.1 ((h𝒳 X hX).disjoint_unionSites (h𝒳 X' hX') hne)
      ((h𝒳 X hX).treatedBox_subset_unionSites hpX) ((h𝒳 X' hX').treatedBox_subset_unionSites
        (h p (by rw [dinf_self]; omega)).1)
  exact h z hz

/-- **The sites near `𝒲₂` lie in the box** (Core, the proof of `prop:second-configuration`): a site
`z` within `4M_c a_h` of a site `p` of a box `Λ_X` which is within `8M_c a_h` of `𝒲₂` lies in `Λ_X`,
and in `𝒲₃`. -/
theorem mem_treatedBox_of_dinf_le (hL : 28 ≤ C.L) (heMc : eMc + 2 ≤ C.eM)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) {p z : Site C.size}
    (hpX : p ∈ ℓ.treatedBox P X)
    (hp : p ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (8 * C.L ^ eMc * C.L ^ P.oldOrder n))
    (hz : dinf p z ≤ 4 * C.L ^ eMc * C.L ^ P.oldOrder n) :
    z ∈ ℓ.treatedBox P X ∧ z ∈ ℓ.chainNbhd P 𝒳 3 :=
  h𝒳.mem_treatedBox_of_add_dinf_le hL heMc hX hpX hp
    ((Nat.add_le_add_left hz _).trans_eq (by ring))

/-- **The sites of `𝒲₃ ∖ 𝒲₁` have the scale `h` for the old sequence** (Core, the proof of
`prop:second-configuration`: "the sites within this distance lie in the layer `h` of the old
sequence"). -/
theorem sc_chainOldSeq_eq (hL : 28 ≤ C.L) {z : Site C.size} (hz : z ∈ ℓ.chainNbhd P 𝒳 3)
    (hz' : z ∉ ℓ.chainNbhd P 𝒳 1) : (h𝒳.chainOldSeq hL).toDomSeq.sc z = P.oldOrder n := by
  have hc : z ∈ ℓ.chainCollar P 𝒳 := mem_chainCollar.2 ⟨hz, hz'⟩
  exact le_antisymm (DomainSeq.sc_le_of_notMem
    (disjoint_left.1 h𝒳.disjoint_chainCollar_chainOldΩ hc))
      (((h𝒳.chainOldSeq hL).toDomSeq.mem_iff _ _).1 (h𝒳.chainCollar_subset_chainOldΩ hc))

end Region

/-! ### The bounds in the setting of the second link -/

variable {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- The restriction of the reference field to `Y₃^∼`. -/
local notation "U₃" => SupportField.restrict (LocalisedSetting.X 𝔖₃) (ChainCentre.base Z)

/-- The restriction of the reference field to `Y₂^∼`. -/
local notation "U₂" => SupportField.restrict (LocalisedSetting.X 𝔖₂) (ChainCentre.base Z)

/-- The sites `Y_2^+` of the second link are not in `𝒲₁`. -/
theorem notMem_chainNbhd_one_of_mem_plusSites {x : Site C.size} (hx : x ∈ (𝔖₂).plusSites) :
    x ∉ ℓ.chainNbhd P.toOperationParams 𝒳 1 := fun hx₁ ↦ by
  obtain ⟨y, hy, hxy⟩ := mem_siteNbhd.1 (mem_inter.1 hx).2
  have h := h𝒳.chainWidth_lt_dinf (q := 1) hx₁ (mem_sdiff.1 hy).2
  have h' := sixteen_mul_le_chainWidth (n := n) (P := P.toOperationParams) hL
    𝔫.toBoundaryParams.eMc_add_two_le
  have h₀ : 0 < C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n :=
    mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  rw [mul_assoc] at h'
  omega

/-- **`prop:second-configuration`(i)** (Core): `𝒜° = -θ_∂ Ad_v⁻¹𝔞` vanishes at a distance of more
than `8M_c a_h` from `𝒲₂`, and at every site `x` of `Y_2^+` the norm `N(𝒜°; x)` and the Hölder
number `[𝒜°]_{β_d}(x)` of the second link are at most `1300 (K s + τ₀ + t_Λ) a_h/a_n`; within the
distance the unit of the second link is `a_h`. -/
theorem IsFirstFrame.innerForm_le {K τ₀ s t : ℝ} {B : FlowBase N C.toScales}
    {h₀ h₀' : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
    {y₃ A' : Form1 N C.size} {k₃ v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {θ : Site C.size → ℝ}
    (hK : h𝒳.IsFirstFrame hL 𝔫 ν Y Y₂ Z K τ₀ s B h₀ y₃ k₃)
    (hB : IsBaseRep 𝔖₃ 𝔫.cubeTest.hG ν.βd τ₀ ((U₃).extend 1).toConfig B.form B.config)
    (hv : ℓ.IsSecondBoxes P 𝒳 Y₂ ((1 + ν.βd) / 2) t Z.base.toConfig h₀' v A')
    (hθ : IsHoleCutoff C.toScales 𝔫.toBoundaryParams.eMc (P.oldOrder n)
      (ℓ.chainNbhd P.toOperationParams 𝒳 2) θ)
    (hY₂ : (C.pi n ℓ.ord_le).enlargeSites 1 ((C.pi n ℓ.ord_le).unionSites Y₂) ⊆
      (C.pi n ℓ.ord_le).unionSites Y) (hβ₀ : 0 ≤ ν.βd) (hβ₁ : ν.βd ≤ 1) (hKs : 0 ≤ K * s)
    (hτ₀ : 0 ≤ τ₀) (ht : 0 ≤ t) (hsmall : K * s + τ₀ + t ≤ 1 / 2048) :
    (∀ μ, ∀ x ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (8 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n),
      innerForm θ v (ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A') μ x = 0) ∧
    ∀ x ∈ (𝔖₂).plusSites,
      unitNorm ((U₂).extend 1).toConfig (innerForm θ v (ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A'))
          ((𝔖₂).D.spacingAt x) x ≤
        1300 * (K * s + τ₀ + t) * (C.spacing (P.oldOrder n) / C.spacing n) ∧
      (𝔖₂).unitHolder ν.βd ((U₂).extend 1).toConfig
          (innerForm θ v (ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A')) x ≤
        1300 * (K * s + τ₀ + t) * (C.spacing (P.oldOrder n) / C.spacing n) := by
  refine ⟨fun μ x hx ↦ innerForm_eq_zero hθ hx μ, fun x hx ↦ ?_⟩
  set 𝔞 := ℓ.secondForm P 𝒳 Y₂ v y₃ B.form A' with h𝔞
  set h := P.oldOrder n with hh
  have hLh : 0 < C.L ^ h := pow_pos C.L_pos _
  have hMc : 28 ≤ C.L ^ 𝔫.toBoundaryParams.eMc :=
    hL.trans (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
  have hMh : 28 * C.L ^ h ≤ C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ h := Nat.mul_le_mul_right _ hMc
  have hspn := C.spacing_pos n
  have hsph := C.spacing_pos h
  have hr₀ : 0 ≤ 1300 * (K * s + τ₀ + t) * (C.spacing h / C.spacing n) := by positivity
  have hx₁ := notMem_chainNbhd_one_of_mem_plusSites hx
  by_cases hnear : ∃ p μ, dinf x p ≤ C.L ^ h + 1 ∧ innerForm θ v 𝔞 μ p ≠ 0
  · -- a site next to the hole
    obtain ⟨p, μ, hxp, hp⟩ := hnear
    have hpW : p ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (8 * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ h) := by
      by_contra hpW
      exact hp (innerForm_eq_zero hθ hpW μ)
    obtain ⟨X, hX, hXY, hpX⟩ : ∃ X ∈ 𝒳, X ⊆ Y₂ ∧ p ∈ ℓ.treatedBox P.toOperationParams X := by
      by_contra hne
      refine hp ?_
      rw [innerForm, h𝔞, secondForm, ite_eq_right hne]
      simp [Ad]
    have hbox {z} (hz : dinf p z ≤ 4 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ h)) :=
      h𝒳.mem_treatedBox_of_dinf_le hL 𝔫.toBoundaryParams.eMc_add_two_le hX hpX hpW
        (hz.trans_eq (mul_assoc _ _ _).symm)
    have hxz {z} (hz : dinf x z ≤ 2 * C.L ^ h + 2) :
        dinf p z ≤ 4 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ h) := by
      have := dinf_triangle p x z
      rw [dinf_comm p x] at this
      omega
    have hsc : (𝔖₂).D.toDomSeq.sc x = h :=
      h𝒳.sc_chainOldSeq_eq hL (hbox (hxz (by simp))).2 hx₁
    have hsub : ℓ.treatedBox P.toOperationParams X ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ :=
      (h𝒳 X hX).treatedBox_subset_unionSites.trans (CubeGrid.unionSites_mono hXY)
    have hsub₂ : ℓ.treatedBox P.toOperationParams X ⊆ (𝔖₂).X :=
      hsub.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
    have hsub₃ : ℓ.treatedBox P.toOperationParams X ⊆ (𝔖₃).Y := hsub₂.trans hY₂
    have hXY' : X ⊆ Y := fun a ha ↦ by
      have h := hY₂ ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _ (mem_unionSites.2
        ((CubeGrid.cubeOf_centre (g := C.pi n ℓ.ord_le) a).symm ▸ hXY ha :
          (C.pi n ℓ.ord_le).cubeOf ((C.pi n ℓ.ord_le).centre a) ∈ Y₂)))
      rwa [mem_unionSites, CubeGrid.cubeOf_centre] at h
    have hstep (z : Site C.size) (μ) : dinf z (z + unit _ μ) ≤ 1 := by
      rw [dinf_comm]; exact dinf_add_unit z μ
    have hin (z) (hz : dinf x z ≤ C.L ^ h) :
        IsInnerSite (ℓ.treatedBox P.toOperationParams X) z := by
      have h₁ (μ) := (dinf_triangle x z (z + unit _ μ)).trans (Nat.add_le_add hz (hstep z μ))
      have h₂ (μ ν) := (dinf_triangle x (z + unit _ μ) (z + unit _ μ + unit _ ν)).trans
        (Nat.add_le_add (h₁ μ) (hstep _ ν))
      exact fun ν ↦ ⟨mem_bondsIn.2 ⟨(hbox (hxz (hz.trans (by omega)))).1,
        (hbox (hxz ((h₁ ν).trans (by omega)))).1⟩, fun μ ↦ mem_bondsIn.2
          ⟨(hbox (hxz ((h₁ μ).trans (by omega)))).1, (hbox (hxz ((h₂ μ ν).trans (by omega)))).1⟩⟩
    have hU₃ := SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₃).X Z.base 1
    have hU₂ := SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₂).X Z.base 1
    have hsc₃ {z} (hz : z ∈ ℓ.treatedBox P.toOperationParams X) :=
      sc_firstSetting_D_of_mem_treatedBox (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams) (hL := hL) hX hXY' hz
    have hsc₃' {z} (hz : z ∈ ℓ.treatedBox P.toOperationParams X) :=
      sc_firstSetting_D'_of_mem_treatedBox (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams) (hL := hL)
        hX hXY' hz
    have hxX := (hbox (hxz (z := x) (by simp))).1
    have hxx : dinf x x ≤ C.L ^ h := by simp
    -- the two forms in the box
    have form {c : Form1 N C.size} {τ : ℝ} (hc : ∀ z ∈ (𝔖₃).Y,
        (𝔖₃).IsFormBoundAt ν.βd ((U₃).extend 1).toConfig c z z τ) (hτ : τ ≤ K * s + τ₀) :
        (∀ z, dinf x z ≤ C.L ^ h → unitNorm Z.base.toConfig c (C.spacing n) z ≤ K * s + τ₀) ∧
        ∀ z γ, IsShortest x z γ → d1 x z ≤ C.L ^ h →
          C.spacing n ^ 2 * gradIncrement Z.base.toConfig c x z γ ≤
            (K * s + τ₀) * ((d1 x z : ℝ) / C.L ^ n) ^ ((1 + ν.βd) / 2) := by
      refine ⟨fun z hz ↦ ?_, fun z γ hγ hz ↦ ?_⟩
      · have hzX := (mem_bondsIn.1 (hin z hz 0).1).1
        have := (hc z (hsub₃ hzX)).1
        rw [DomainSeq.spacingAt, hsc₃ hzX] at this
        rw [← unitNorm_congr hU₃ ((𝔖₃).Y_subset_X (hsub₃ hzX)) ((𝔖₃).add_unit_mem_X (hsub₃ hzX))]
        exact this.trans hτ
      · have hzX := (mem_bondsIn.1 (hin z ((dinf_le_d1 x z).trans hz) 0).1).1
        have hzn : d1 x z ≤ C.L ^ n := hz.trans (Nat.pow_le_pow_right C.L_pos (P.oldOrder_le n))
        have := (hc x (hsub₃ hxX)).2 z ((𝔖₃).Y_subset_X (hsub₃ hzX)) γ hγ
          (hzn.trans_eq (by rw [hsc₃' hxX]))
        rw [DomainSeq.spacingAt, DomainSeq.spacingAt, hsc₃ hxX, hsc₃' hxX, ← sq] at this
        rw [← gradIncrement_congr (D := (𝔖₃).D) hU₃ ((𝔖₃).unitCube_subset x (hsub₃ hxX)) hγ
          (hzn.trans_eq (by rw [hsc₃ hxX]))]
        exact this.trans (mul_le_mul_of_nonneg_right hτ (by positivity))
    have f₁ := form hK.isFormBoundAt (by linarith)
    have f₂ := form (c := B.form) (τ := τ₀)
      (fun z hz ↦ ⟨hB.unitNorm_le z hz, hB.gradIncrement_le z hz⟩) (by linarith)
    have key := (hv.isBoxFrame X hX hXY).innerForm_le (GField.isGField_toConfig _) hv.gauge_mem hθ
      (P.oldOrder_le n) hβ₀ (by linarith : ν.βd ≤ (1 + ν.βd) / 2) (by linarith)
      (fun b hb ↦ secondForm_of_mem hX hXY (mem_bondsIn.1 hb).1) hin ht
      (fun z hz ↦ ⟨f₁.1 z hz, f₂.1 z hz⟩) (fun z γ hγ hz ↦ ⟨f₁.2 z γ hγ hz, f₂.2 z γ hγ hz⟩) hsmall
    have hcube : (𝔖₂).D.unitCube x ⊆ (𝔖₂).X := fun z hz ↦ by
      rw [DomainSeq.unitCube, hsc] at hz
      have := mem_siteBox.1 hz
      rw [dinf_comm] at this
      exact hsub₂ (hbox (hxz (by omega))).1
    rw [LocalisedSetting.unitHolder_le_iff hr₀, DomainSeq.spacingAt, hsc]
    refine ⟨?_, fun z _ γ _ hz hγ ↦ ?_⟩
    · rw [unitNorm_congr hU₂ (hsub₂ hxX)
        fun μ ↦ hsub₂ (mem_bondsIn.1 (hin x hxx μ).1).2]
      refine key.1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      linarith
    · rw [gradIncrement_congr (D := (𝔖₂).D) hU₂ hcube hγ (hz.trans_eq (by rw [hsc]))]
      exact key.2 z γ hγ hz
  · -- away from the hole
    push Not at hnear
    have hzero : ∀ μ p, dinf x p ≤ C.L ^ (𝔖₂).D.toDomSeq.sc x + 1 → innerForm θ v 𝔞 μ p =
        (0 : Form1 N C.size) μ p := fun μ p hp ↦ by
      rcases le_or_gt ((𝔖₂).D.toDomSeq.sc x) h with hj | hj
      · exact hnear p μ (hp.trans (Nat.add_le_add_right (Nat.pow_le_pow_right C.L_pos hj) _))
      · refine innerForm_eq_zero hθ (fun hpW ↦ ?_) μ
        obtain ⟨w, hw, hpw⟩ := mem_siteNbhd.1 hpW
        obtain ⟨i, hi⟩ : ∃ i, (𝔖₂).D.toDomSeq.sc x = i + 1 := ⟨_, (Nat.succ_pred (by omega)).symm⟩
        have hxi : x ∈ ℓ.chainOldΩ P.toOperationParams 𝒳 (i + 1) :=
          hi ▸ ((𝔖₂).D.toDomSeq.mem_sc x)
        have h₁ := h𝒳.distGE_chainOldΩ_chainNbhd hL 𝔫.toBoundaryParams.eMc_add_two_le
          (i := i) (by omega) x hxi w hw
        have h₂ : C.L ^ (i - h) * C.L ^ h = C.L ^ i := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        have h₃ : (4 + 27 * C.L ^ (i - h)) * C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ h =
            4 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ h) +
              27 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ i) := by rw [← h₂]; ring
        have h₄ : C.L ^ h ≤ C.L ^ i := Nat.pow_le_pow_right C.L_pos (by omega)
        have h₅ := Nat.mul_le_mul_left (C.L ^ 𝔫.toBoundaryParams.eMc) h₄
        have h₆ : C.L ^ (i + 1) ≤ C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ i := by
          rw [pow_succ']
          exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _)
        have h₇ := dinf_triangle x p w
        rw [hi] at hp
        rw [mul_assoc] at hpw
        change _ ≤ _ at h₁
        rw [h₃] at h₁
        omega
    rw [unitNorm_congr_form (c' := 0) fun μ p hp ↦ hzero μ p (hp.trans (Nat.le_add_left _ _)),
      LocalisedSetting.unitHolder_congr_form (c' := 0) hzero, unitNorm_zero]
    refine ⟨hr₀, (LocalisedSetting.unitHolder_le_iff hr₀).2 fun z _ γ _ _ _ ↦ ?_⟩
    rw [gradIncrement_zero, mul_zero]
    positivity

end Label.AreSmallOld

end CoreLean.WilsonLoop
