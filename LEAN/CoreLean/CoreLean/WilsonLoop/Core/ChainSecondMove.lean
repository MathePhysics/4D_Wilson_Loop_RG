module

public import CoreLean.WilsonLoop.Core.BoundaryFieldThird
public import CoreLean.WilsonLoop.Core.ChainSecondFrame
public import CoreLean.WilsonLoop.Core.UnitBound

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
* `Label.AreSmallOld.isUnitBoundAt_of_isFormBoundAt`: the bounds of the forms of the first link near
  a site of a box, in the unit `a_n`.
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
neighbourhood of radius `a_h` consists of inner sites of the box: `N(𝒜°; p) ≤ 24 (q + t) a_h/a_n` in
this neighbourhood and `[𝒜°]_β(x) ≤ 1300 (q + t) a_h/a_n` in the unit `a_h`, if `𝔶₃` and `𝐒₀` have
the bound `q` near `x` in the unit `a_n`, with the exponent `β'`. -/
theorem IsBoxFrame.innerForm_le (hF : IsBoxFrame S G n β' t Λ U v A) (hU : IsGField G U)
    (hv : ∀ x, v x ∈ G.carrier) (hθ : IsHoleCutoff S eMc h W θ) (hh : h ≤ n) (hβ₀ : 0 ≤ β)
    (hβ : β ≤ β') (hβ' : β' ≤ 1)
    (h𝔞 : ∀ b ∈ bondsIn Λ, 𝔞 b.1 b.2 = frameForm S v Y B A b.1 b.2)
    (hx : ∀ p, d1 x p ≤ S.L ^ h → IsInnerSite Λ p) (ht : 0 ≤ t)
    (hY : IsUnitBoundAt S U Y n (S.L ^ h) β' x q q)
    (hB : IsUnitBoundAt S U B n (S.L ^ h) β' x q q) (hq : q + t ≤ 1 / 2048) :
    IsUnitBoundAt S U (innerForm θ v 𝔞) h (S.L ^ h) β x
      (24 * (q + t) * (S.spacing h / S.spacing n))
      (1300 * (q + t) * (S.spacing h / S.spacing n)) := by
  have hq₀ := hY.nonneg
  have hσ : 0 ≤ S.spacing h / S.spacing n := (div_pos (S.spacing_pos h) (S.spacing_pos n)).le
  have hqσ : 0 ≤ (q + t) * (S.spacing h / S.spacing n) := by positivity
  refine ((hF.isUnitBoundAt_frameForm hU hv (Nat.pow_le_pow_right S.L_pos hh) hβ' hx hY
    hB hq).congr_form fun p hp ν ↦ ⟨(h𝔞 _ (hx p hp ν).1).symm,
      fun μ ↦ (h𝔞 _ ((hx p hp ν).2 μ)).symm⟩).innerForm hU hv hθ.isUnitCutoff hh
        le_rfl hβ₀ hβ (hβ.trans hβ') (by positivity) |>.mono ?_ ?_ <;> linarith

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
  have h := h𝒳.chainWidth_lt_dinf (q := 1) hx₁ (mem_sdiff.1 (mem_inter.1 hy).1).2
  have h' := sixteen_mul_le_chainWidth (n := n) (P := P.toOperationParams) hL
    𝔫.toBoundaryParams.eMc_add_two_le
  have h₀ : 0 < C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n :=
    mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  rw [mul_assoc] at h'
  omega

/-- **The bounds of a form of the first link near a site of a box**, in the unit `a_n`: the sites of
the box have the scale `n` for both sequences of the first link. -/
theorem isUnitBoundAt_of_isFormBoundAt {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    (hXY : X ⊆ Y) {x : Site C.size} {r : ℕ} (hr : r ≤ C.L ^ n)
    (hx : ∀ p, d1 x p ≤ r → IsInnerSite (ℓ.treatedBox P.toOperationParams X) p)
    {c : Form1 N C.size} {τ : ℝ} (hc : ∀ z ∈ (𝔖₃).Y,
      (𝔖₃).IsFormBoundAt ν.βd ((U₃).extend 1).toConfig c z z τ) :
    IsUnitBoundAt C.toScales Z.base.toConfig c n r ((1 + ν.βd) / 2) x τ τ := by
  have hU₃ := SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₃).X Z.base 1
  have hsub {z} (hz : z ∈ ℓ.treatedBox P.toOperationParams X) : z ∈ (𝔖₃).Y :=
    mem_inter.2 ⟨CubeGrid.unionSites_mono hXY ((h𝒳 X hX).treatedBox_subset_unionSites hz),
      mem_union_right _
        (mem_treatedRegion.2 ⟨X, hX, (h𝒳 X hX).treatedBox_subset_unionSites hz⟩)⟩
  have hsc {z} (hz : z ∈ ℓ.treatedBox P.toOperationParams X) :=
    sc_firstSetting_D_of_mem_treatedBox (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams) (hL := hL) hX hXY hz
  have hsc' {z} (hz : z ∈ ℓ.treatedBox P.toOperationParams X) :=
    sc_firstSetting_D'_of_mem_treatedBox (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams) (hL := hL) hX
      hXY hz
  have hin (z) (hz : d1 x z ≤ r) := (mem_bondsIn.1 (hx z hz 0).1).1
  have hxX := hin x (by simp [d1_self])
  refine ⟨fun z hz ↦ ?_, fun z γ hγ hz ↦ ?_⟩
  · have hzX := hin z hz
    have := (hc z (hsub hzX)).1
    rw [DomainSeq.spacingAt, hsc hzX] at this
    rwa [← unitNorm_congr hU₃ ((𝔖₃).Y_subset_X (hsub hzX)) ((𝔖₃).add_unit_mem_X (hsub hzX))]
  · have hzn := hz.trans hr
    have := (hc x (hsub hxX)).2 z ((𝔖₃).Y_subset_X (hsub (hin z hz))) γ hγ
      (hzn.trans_eq (by rw [hsc' hxX]))
    rw [DomainSeq.spacingAt, DomainSeq.spacingAt, hsc hxX, hsc' hxX, ← sq] at this
    rwa [← gradIncrement_congr (D := (𝔖₃).D) hU₃ ((𝔖₃).unitCube_subset x (hsub hxX)) hγ
      (hzn.trans_eq (by rw [hsc hxX]))]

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
      subset_inter (hsub.trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)) fun _ hz ↦
        mem_union_right _
          (mem_treatedRegion.2 ⟨X, hX, (h𝒳 X hX).treatedBox_subset_unionSites hz⟩)
    have hXY' : X ⊆ Y := unionSites_subset_unionSites.1 ((unionSites_mono hXY).trans
      ((CubeGrid.subset_enlargeSites _ 1 _).trans hY₂))
    have hin (z) (hz : d1 x z ≤ C.L ^ h) :
        IsInnerSite (ℓ.treatedBox P.toOperationParams X) z :=
      isInnerSite_of_forall_dinf_le (fun p hp ↦ (hbox (hxz (hp.trans (by omega)))).1)
        ((dinf_le_d1 x z).trans hz)
    have hU₂ := SupportField.eqOnBondsIn_toConfig_extend_restrict (𝔖₂).X Z.base 1
    have hxX := (hbox (hxz (z := x) (by simp))).1
    have hhn : C.L ^ h ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos (P.oldOrder_le n)
    have key := (hv.isBoxFrame X hX hXY).innerForm_le (GField.isGField_toConfig _) hv.gauge_mem hθ
      (P.oldOrder_le n) hβ₀ (by linarith : ν.βd ≤ (1 + ν.βd) / 2) (by linarith)
      (fun b hb ↦ secondForm_of_mem hX hXY (mem_bondsIn.1 hb).1) hin ht (q := K * s + τ₀)
      ((isUnitBoundAt_of_isFormBoundAt hX hXY' hhn hin hK.isFormBoundAt).mono (by linarith)
        (by linarith))
      ((isUnitBoundAt_of_isFormBoundAt hX hXY' hhn hin (c := B.form) (τ := τ₀)
        fun z hz ↦ ⟨hB.unitNorm_le z hz, hB.gradIncrement_le z hz⟩).mono (by linarith)
          (by linarith)) hsmall
    have hcube : (𝔖₂).D.unitCube x ⊆ (𝔖₂).X := fun z hz ↦ by
      rw [DomainSeq.unitCube, hsc] at hz
      have := mem_siteBox.1 hz
      rw [dinf_comm] at this
      exact hsub₂ (hbox (hxz (by omega))).1
    rw [LocalisedSetting.unitHolder_le_iff hr₀, DomainSeq.spacingAt, hsc]
    refine ⟨?_, fun z _ γ _ hz hγ ↦ ?_⟩
    · rw [unitNorm_congr hU₂ (hsub₂ hxX)
        fun μ ↦ hsub₂ (mem_bondsIn.1 (hin x (by simp [d1_self]) μ).1).2]
      refine (key.unitNorm_le x (by simp [d1_self])).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      linarith
    · rw [gradIncrement_congr (D := (𝔖₂).D) hU₂ hcube hγ (hz.trans_eq (by rw [hsc]))]
      exact key.gradIncrement_le z γ hγ hz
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
