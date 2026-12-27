module

public import CoreLean.WilsonLoop.Core.ChainCutTrivial
public import CoreLean.WilsonLoop.Core.ComparisonNumbers
public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.PlaquetteComparison
public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict
public import CoreLean.WilsonLoop.Core.StepWordExpansion

/-!
# The configuration `U_{1,2}` is regular for the old sequence: (H3) of `prop:chain-regular`

The member `U_{1,2}` of the chain is the minimiser of the cut sequence, so that it lies in the set
`𝔘` of this sequence.  The hypothesis (H3) of the chain asks for the set `𝔘(α₀)` of the **old**
sequence, whose domains are larger next to the surface `∂𝒲₂`.  Away from the surface the two
sequences agree, and next to it `U_{1,2}` is a gauge transform of `e^{ia₀H}` with `H` small in the
unit `a_h` (`eq:cut-trivial`, `Core/ChainCutTrivial.lean`), so that its plaquettes and its current
have the bounds of the unit `a_h`.

## Main definitions

* `MinimiserConstants.cutFactor`: the number `C = B₃ max{1, 40 L⁸ C_c C_s}`.
* `MinimiserConstants.IsCutConstant`: `U_{1,2} ∈ 𝔘(C a)` for data regular with `a ≤ a₂`, at a block
  size `M_c`.

## Main statements

* `plaqDev_spacingMove_one_le`, `norm_current_spacingMove_one_le`: the plaquettes and the current of
  a small move of the trivial field, from the size of the form next to the plaquette or the bond.
* `Label.AreSmallOld.chainCutMember_mem_regularFields`: **`U_{1,2} ∈ 𝔘(C a)`** of the old sequence
  on `W⁺`; `Label.AreSmallOld.restrict_chainCutMember_mem_regularFields`: the same on `𝒴 ∩ W⁺`.
* `MinimiserConstants.exists_forall_eventually_isCutConstant`: the numbers exist, and the conditions
  of `eq:layer-condition` hold for every large `M_c`.

## Implementation notes

* The number `a` of the regularity of the data is a variable.  The Core has `a = 2 a_⋆` and
  `α₀ = 4 C_h C_s B₃ a_⋆`, `C_h = 20 L¹⁰ C_c`, that is `40 L¹⁰ C_c C_s B₃ a`; the factor `40 L⁸`
  here is smaller by `L²`.  The maximum with `1` stands for the sites off the surface, where the
  bound is `B₃ a`.
* The order of the choices is that of the Core: the numbers of `prop:comparison`, those of
  `thm:minimiser`, `C_s` and `a₂`, and only then the block size `M_c`.

## References

* Core: `prop:chain-regular`, (H3) of `sec:chain`, `eq:cut-trivial`, `cor:moved-plaquette`,
  `eq:current-expansion`, `eq:current-remainder`, `eq:layer-condition`, `def:regular-fields`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

/-- **The plaquettes of a small move of the trivial field** (Core, `cor:moved-plaquette` with the
trivial gauge field): if the left side of `eq:comparison` for `H`, in the unit `a_n`, is at most
`ρ ≤ 1/512` at the corners `x`, `x + μ`, `x + ν`, then `|(e^{ia₀H})^w(∂p) - 1| ≤ 10ρ (a₀/a_n)²`. -/
theorem plaqDev_spacingMove_one_le [NeZero N] {H : Form1 N S.size}
    {hH : ∀ μ x, H μ x ∈ G.lie} {w : Site S.size → G.carrier} {ρ : ℝ} {n : ℕ} {x : Site S.size}
    {μ ν : Fin 4} (hx : ∀ z ∈ ({x, x + unit _ μ, x + unit _ ν} : Finset (Site S.size)),
      comparisonFieldSize (1 : GField G S.size) H (S.spacing n) z ≤ ρ) (hρ : ρ ≤ 1 / 512) :
    (plaqDev ((1 : GField G S.size).spacingMove hH w) (x, μ, ν) : ℝ) ≤
      10 * ρ * (S.spacing 0 / S.spacing n) ^ 2 := by
  have h := IsComparisonMove.plaqDev_spacingMove_le (V := (1 : GField G S.size)) (hH := hH) (w := w)
    hx le_rfl (by simp [plaqDev_one]) (by norm_num) hρ
  rwa [zero_add] at h

/-- **The current of a small move of the trivial field** (Core, `eq:current-expansion`,
`eq:current-remainder` at the trivial gauge field): if the left side of `eq:comparison` for `H`, in
the unit `a_n`, is at most `ρ ≤ 1/(512N)` at the sites of `X`, then the current of `(e^{ia₀H})^w` at
an inner bond of `X` is at most `4ρ a_n⁻³`: at most `ρ a_n⁻³` from `D^*DH`, and `3ρ a_n⁻³` from the
remainder. -/
theorem norm_current_spacingMove_one_le [NeZero N] (hG : G.LieInput) {H : Form1 N S.size}
    {hH : ∀ μ x, H μ x ∈ G.lie} {w : Site S.size → G.carrier} {ρ : ℝ} {n : ℕ}
    {X : Finset (Site S.size)}
    (hX : ∀ z ∈ X, comparisonFieldSize (1 : GField G S.size) H (S.spacing n) z ≤ ρ)
    (hρ : ρ ≤ 1 / (512 * N)) {b : Fin 4 × Site S.size} (hb : b ∈ innerBondsIn X) :
    ‖current (S.spacing 0 : ℂ) hG ((1 : GField G S.size).spacingMove hH w).toConfig b.1 b.2‖ ≤
      4 * ρ / S.spacing n ^ 3 := by
  set s := S.spacing n
  have ha₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have hs : 0 < s := S.spacing_pos n
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hbX := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1
  have hρ₀ : 0 ≤ ρ := (comparisonFieldSize_nonneg _ H hs.le b.2).trans (hX _ hbX)
  have hNρ : 512 * N * ρ ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hρ
    linarith
  have hsmall : ρ ≤ 1 / (48 * Real.sqrt N) := hρ.trans <| by
    gcongr
    · norm_num
    · exact (Real.sqrt_le_sqrt (by nlinarith)).trans (Real.sqrt_sq (by positivity)).le
  have hD : s ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) 1 (D1 (S.spacing 0 : ℂ) 1 H) b.1 b.2‖ ≤ ρ := by
    refine le_trans ?_ ((localisedFieldSize_le_comparisonFieldSize (1 : GField G S.size) H hs.le
      le_rfl b.2 0 0 0 b.1).trans (hX _ hbX))
    exact le_add_of_nonneg_left (by positivity)
  have hF := pow_mul_norm_currentRemainder_one_le_of_mul_le_on (S.spacing 0 : ℂ) hG
    (Complex.ofReal_ne_zero.2 ha₀.ne') (fun μ x ↦ GaugeGroup.lie_subset_lieC (hH μ x)) (D := X)
    (w := s) (ε := ρ) (by rw [Complex.norm_real, Real.norm_of_nonneg ha₀.le]
                          exact S.spacing_monotone n.zero_le)
    (fun c hc ↦ (mul_norm_le_comparisonFieldSize (1 : GField G S.size) H hs.le _ _).trans
      (hX _ (mem_bondsIn.1 hc).1))
    (fun y ν μ hy ↦ (sq_mul_norm_Dfw_le_comparisonFieldSize (1 : GField G S.size) H hs.le _ _
      _).trans (hX _ (hy (mem_plaqCorners_self _ _ _)))) hsmall hb
  rw [le_div_iff₀' (pow_pos hs 3), GField.spacingMove, GField.toConfig_gauge,
    current_gauge_of_mem_carrier _ hG _ fun y ↦ (w y).2, AdF1, G.opNorm_Ad (w _).2,
    GField.toConfig_move_smul _ hH, GField.toConfig_one, current_expMul, current_one, zero_add]
  calc s ^ 3 * ‖(Ds2 (S.spacing 0 : ℂ) 1 (D1 (S.spacing 0 : ℂ) 1 H) +
        currentRemainder (S.spacing 0 : ℂ) hG 1 H) b.1 b.2‖
      ≤ s ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) 1 (D1 (S.spacing 0 : ℂ) 1 H) b.1 b.2‖ +
          s ^ 3 * ‖currentRemainder (S.spacing 0 : ℂ) hG 1 H b.1 b.2‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ ρ + 512 * N * (2 * ρ ^ 2 + ρ ^ 3) := add_le_add hD hF
    _ = ρ + 512 * N * ρ * (2 * ρ + ρ ^ 2) := by ring
    _ ≤ 4 * ρ := by
        nlinarith [mul_le_mul_of_nonneg_right hNρ (show 0 ≤ 2 * ρ + ρ ^ 2 by positivity)]

/-! ### The member `U_{1,2}` -/

/-- **The number `C = B₃ max{1, 40 L⁸ C_c C_s}`** with `U_{1,2} ∈ 𝔘(C a)` for data regular with `a`:
`10 L⁸ C_c · 4 C_s B₃` from `eq:cut-trivial` next to the surface, and `B₃` from `thm:minimiser`(i)
away from it.  The Core's `4 C_h C_s B₃ a_⋆`, `C_h = 20 L¹⁰ C_c`, is `40 L¹⁰ C_c C_s B₃ a` for
`a = 2 a_⋆`. -/
def MinimiserConstants.cutFactor [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
    (K : MinimiserConstants G r L) (Q : ComparisonConstants) (Cs : ℝ) : ℝ :=
  K.B₃ * max 1 (40 * (L : ℝ) ^ 8 * Q.Cc L * Cs)

namespace Label.AreSmallOld

variable [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
  {𝔟 : BoundaryParams C G} (hL : 28 ≤ C.L) {K : MinimiserConstants G 𝔟.r C.L}
  {Q : ComparisonConstants} {Cs a₁ a : ℝ} {V W₀ : Data G C.toScales}

/-- **`U_{1,2}` lies in the set `𝔘(C a)` of the old sequence on `W⁺`** (Core, (H3) of
`prop:chain-regular`, the proof step "The hypothesis (H3)"), for data `𝖵^c` regular on the cut
sequence with a constant `0 ≤ a ≤ a₁`, `C = B₃ max{1, 40 L⁸ C_c C_s}` (`cutFactor`), and
`θ = L⁸ C_c · 4 C_s B₃ a ≤ 1/(512N)`.

A plaquette or a bond of a domain `Ω''_j` with a corner or an end within `½ M R_{h+1} a_{h+1} - 2a₀`
of the surface lies in `𝒲₃ \ 𝒲₁`, so that `j ≤ h`, and there the plaquettes of `U_{1,2}` are at most
`10θ (a₀/a_h)²` and its current is at most `4θ a_h⁻³` (`eq:cut-trivial`).  The others are plaquettes
and bonds of the domain `Ω^c_j` of the cut sequence, for which `thm:minimiser`(i) gives `B₃ a`. -/
theorem chainCutMember_mem_regularFields (h : 𝔟.IsOfMinimiser K)
    (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hT : K.HasTrivialDataBound 𝔟.hr 𝔟.hG Q Cs a₁)
    (ha₁ : a₁ ≤ K.a₁v) (hQ : Q.LayerCondition C.L 𝔟.eMc) (ha₀ : 0 ≤ a) (ha : a ≤ a₁)
    (hθ : (C.L : ℝ) ^ 8 * Q.Cc C.L * (4 * Cs * K.B₃ * a) ≤ 1 / (512 * N))
    (hV : IsRegularData 𝔟.hr cutSeq[h𝒳, hL, 𝔟] ℓ.supportPlus (ℓ.chainCutData P 𝒳 V W₀) a) :
    h𝒳.chainCutMember 𝔟 hL V W₀ ∈
      regularFields (h𝒳.chainOldSeq hL) ℓ.supportPlus 𝔟.hG (K.cutFactor Q Cs * a) := by
  obtain ⟨H, hH, w, heq, -, -, hsize⟩ :=
    h𝒳.exists_chainCutMember_eq_spacingMove_one hL h hK hT ha₁ hQ ha₀ ha hV
  set θ := (C.L : ℝ) ^ 8 * Q.Cc C.L * (4 * Cs * K.B₃ * a) with hθdef
  have hB₃ := K.B₃_nonneg
  have hBα : K.B₃ * a ≤ K.cutFactor Q Cs * a :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB₃ (le_max_left _ _)) ha₀
  have hθα : 10 * θ ≤ K.cutFactor Q Cs * a := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hB₃) ha₀)
    rw [hθdef]; ring
  have hα : 0 ≤ K.cutFactor Q Cs * a := (mul_nonneg hB₃ ha₀).trans hBα
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hθ' : θ ≤ 1 / 512 := hθ.trans (by gcongr; linarith)
  -- `U_{1,2}` is regular for the cut sequence
  have hUn := h.minimiserUniquenessHyp_chainCutSeq hK h𝒳 hL
  have hreg : h𝒳.chainCutMember 𝔟 hL V W₀ ∈
      regularFields cutSeq[h𝒳, hL, 𝔟] ℓ.supportPlus 𝔟.hG (K.cutFactor Q Cs * a) := by
    rw [chainCutMember, hUn.measurableAxialMinimiser_eq]
    exact regularFields_mono hBα (hUn.axialMinimiser_mem_regularFields _ ha₀
      (h.a₁v_eq.symm ▸ ha.trans ha₁) hV)
  generalize h𝒳.chainCutMember 𝔟 hL V W₀ = U at heq hreg ⊢
  have heqOn : EqOnBondsIn (ℓ.chainCollar P 𝒳 ∩ ℓ.supportPlus) (U.extend 1).toConfig
      ((1 : GField G C.size).spacingMove hH w).toConfig := fun b hb ↦
    congrArg Subtype.val (congrFun heq ⟨b, hb⟩)
  set d := chainWidth C n P / 2 - 2
  have hc := 𝔟.eMc_add_two_le
  have hhalf := minimalDepthBound_add_le_half_chainWidth (n := n) (P := P) hL hc
  have hp : 0 < C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n :=
    Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  -- off the strip the domains of the two sequences agree
  have hoff : ∀ {j x}, x ∈ (h𝒳.chainOldSeq hL).Ω j → x ∉ ℓ.chainStrip P 𝒳 d →
      x ∈ cutSeq[h𝒳, hL, 𝔟].Ω j := fun hx hxd ↦
    mem_chainCutΩ_of_notMem_chainStrip 𝔟.M₁_le (by omega) hx (by omega) hxd
  -- the sites next to the strip lie in the half width
  have hnear : ∀ {x z}, x ∈ ℓ.chainStrip P 𝒳 d → dinf z x ≤ 2 →
      z ∈ ℓ.chainStrip P 𝒳 (chainWidth C n P / 2) := fun hx hz ↦ by
    have := mem_chainStrip_of_dinf_le hx hz
    rwa [show 2 + d = chainWidth C n P / 2 by omega] at this
  have hcollar : ∀ {z}, z ∈ ℓ.chainStrip P 𝒳 (chainWidth C n P / 2) → z ∈ ℓ.chainCollar P 𝒳 :=
    fun hz ↦ h𝒳.chainStrip_subset_chainCollar (Nat.div_le_self _ _) hz
  refine ⟨fun j hj p hp ↦ ?_, fun j hj b hb hbj ↦ ?_⟩
  · obtain ⟨hlt, hpΩ⟩ := mem_plaquettesIn.1 hp
    by_cases hstrip : ∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∉ ℓ.chainStrip P 𝒳 d
    · exact hreg.1 j hj p (mem_plaquettesIn.2 ⟨hlt, fun x hx ↦ mem_inter.2
        ⟨(mem_inter.1 (hpΩ hx)).1, hoff (mem_inter.1 (hpΩ hx)).2 (hstrip x hx)⟩⟩)
    · push Not at hstrip
      obtain ⟨y, hy, hyd⟩ := hstrip
      have hpX : ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2,
          z ∈ ℓ.chainStrip P 𝒳 (chainWidth C n P / 2) := fun z hz ↦ by
        obtain ⟨y', hy', hzy⟩ := mem_siteNbhd.1
          (plaqCorners_subset_siteNbhd hlt.ne (mem_singleton_self y) hy hz)
        rw [mem_singleton.1 hy'] at hzy
        exact hnear hyd (hzy.trans one_le_two)
      have hjh := h𝒳.le_oldOrder_of_mem_chainCollar hL (hcollar (hpX y hy))
        (mem_inter.1 (hpΩ hy)).2
      have ha₀j := C.spacing_pos j
      rw [plaqDev_congr (heqOn.mono fun z hz ↦
        mem_inter.2 ⟨hcollar (hpX z hz), (mem_inter.1 (hpΩ hz)).1⟩)]
      refine (plaqDev_spacingMove_one_le (n := P.oldOrder n) (fun z hz ↦ hsize z (hpX z ?_))
        hθ').trans (mul_le_mul hθα (pow_le_pow_left₀ ?_ ?_ 2) (by positivity) hα)
      · simp only [mem_insert, mem_singleton] at hz
        simp only [plaqCorners, mem_insert, mem_singleton]
        tauto
      · exact div_nonneg (C.spacing_pos 0).le (C.spacing_pos _).le
      · exact div_le_div_of_nonneg_left (C.spacing_pos 0).le ha₀j (C.spacing_monotone hjh)
  · obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hbj
    by_cases hstrip : b.2 ∈ ℓ.chainStrip P 𝒳 d ∨ b.2 + unit _ b.1 ∈ ℓ.chainStrip P 𝒳 d
    swap
    · rw [not_or] at hstrip
      exact hreg.2 j hj b hb (mem_bondsIn.2 ⟨hoff hb₁ hstrip.1, hoff hb₂ hstrip.2⟩)
    have hbd : ∃ y ∈ ℓ.chainStrip P 𝒳 d, dinf b.2 y ≤ 1 := hstrip.elim
      (fun hy ↦ ⟨_, hy, by simp⟩) fun hy ↦ ⟨_, hy, dinf_self_add_unit _ _⟩
    obtain ⟨y, hyd, hby⟩ := hbd
    have hX : ∀ z ∈ siteNbhd {b.2} 1, z ∈ ℓ.chainStrip P 𝒳 (chainWidth C n P / 2) := fun z hz ↦ by
      obtain ⟨y', hy', hzy⟩ := mem_siteNbhd.1 hz
      rw [mem_singleton.1 hy'] at hzy
      exact hnear hyd ((dinf_triangle z b.2 y).trans (add_le_add hzy hby))
    have hbX : b ∈ innerBondsIn (siteNbhd {b.2} 1) :=
      mk_mem_innerBondsIn_siteNbhd (mem_singleton_self _) b.1
    have hjh := h𝒳.le_oldOrder_of_mem_chainCollar hL
      (hcollar (hX b.2 (mem_siteNbhd.2 ⟨_, mem_singleton_self _, by simp⟩))) hb₁
    rw [current_congr_of_eqOnBondsIn _ _ heqOn (mem_innerBondsIn.2 fun ν hν ↦
      ⟨fun z hz ↦ mem_inter.2 ⟨hcollar (hX z ((mem_innerBondsIn.1 hbX ν hν).1 hz)),
          (mem_innerBondsIn.1 hb ν hν).1 hz⟩,
        fun z hz ↦ mem_inter.2 ⟨hcollar (hX z ((mem_innerBondsIn.1 hbX ν hν).2 hz)),
          (mem_innerBondsIn.1 hb ν hν).2 hz⟩⟩)]
    have hθ₀ : 0 ≤ θ := (comparisonFieldSize_nonneg _ H (C.spacing_pos _).le b.2).trans
      (hsize b.2 (hX b.2 (mem_siteNbhd.2 ⟨_, mem_singleton_self _, by simp⟩)))
    exact (norm_current_spacingMove_one_le 𝔟.hG (fun z hz ↦ hsize z (hX z hz)) hθ hbX).trans
      (div_le_div₀ hα (by linarith) (pow_pos (C.spacing_pos j) 3)
        (pow_le_pow_left₀ (C.spacing_pos j).le (C.spacing_monotone hjh) 3))

/-- **`U_{1,2}` on `𝒴 ∩ W⁺` lies in the set `𝔘(C a)` of the old sequence**, with any background:
the restriction of `chainCutMember_mem_regularFields`, for the outer member `U_1`. -/
theorem restrict_chainCutMember_mem_regularFields (h : 𝔟.IsOfMinimiser K)
    (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hT : K.HasTrivialDataBound 𝔟.hr 𝔟.hG Q Cs a₁)
    (ha₁ : a₁ ≤ K.a₁v) (hQ : Q.LayerCondition C.L 𝔟.eMc) (ha₀ : 0 ≤ a) (ha : a ≤ a₁)
    (hθ : (C.L : ℝ) ^ 8 * Q.Cc C.L * (4 * Cs * K.B₃ * a) ≤ 1 / (512 * N))
    (hV : IsRegularData 𝔟.hr cutSeq[h𝒳, hL, 𝔟] ℓ.supportPlus (ℓ.chainCutData P 𝒳 V W₀) a)
    (B : GField G C.size) :
    SupportField.restrict (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus)
        ((h𝒳.chainCutMember 𝔟 hL V W₀).extend B) ∈
      regularFields (h𝒳.chainOldSeq hL) (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.supportPlus) 𝔟.hG
        (K.cutFactor Q Cs * a) :=
  SupportField.restrict_extend_mem_regularFields inter_subset_right
    (h𝒳.chainCutMember_mem_regularFields hL h hK hT ha₁ hQ ha₀ ha hθ hV) B

end Label.AreSmallOld

/-! ### The numbers of a run -/

open Label

namespace MinimiserConstants

variable [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

/-- **`U_{1,2} ∈ 𝔘(C a)` for data regular with `a ≤ a₂`, at the block size `M_c = L^{eMc}`** (Core,
(H3) of `prop:chain-regular`), for the numbers `K` of `thm:minimiser`: for every system of scales
with the scale factor `L`, all numbers `𝔟` of the boundary fields formed with `K` and `M_c`, every
label, and all small and old components `𝒳`, the member `U_{1,2}` lies in the set `𝔘(C a)` of the
old sequence on `W⁺` if the data `𝖵^c` are regular for the cut sequence with a constant
`0 ≤ a ≤ a₂`. -/
def IsCutConstant (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (Cu a₂ : ℝ) (eMc : ℕ) : Prop :=
  ∀ ⦃C : CubeSystem⦄, C.L = L → ∀ (heMc : eMc ≤ C.mT) (𝔟 : BoundaryParams C G),
    𝔟.toCubeTestParams = K.cubeTestParams hr hG C eMc heMc →
    ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : OperationParams⦄ ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄
      (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) ⦃V W₀ : Data G C.toScales⦄ ⦃a : ℝ⦄,
      0 ≤ a → a ≤ a₂ →
      IsRegularData 𝔟.hr cutSeq[h𝒳, hL, 𝔟] ℓ.supportPlus (ℓ.chainCutData P 𝒳 V W₀) a →
      h𝒳.chainCutMember 𝔟 hL V W₀ ∈
        regularFields (h𝒳.chainOldSeq hL) ℓ.supportPlus 𝔟.hG (Cu * a)

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The numbers of (H3) at given numbers of `prop:comparison`**: where `thm:minimiser` holds at
`K` and `prop:comparison` at `Q`, there are `C_s ≥ 1` and `0 < a₂ ≤ a^v_1` with `U_{1,2} ∈ 𝔘(C a)`
for data regular with `a ≤ a₂`, at every large block size `M_c`.  The conditions of
`eq:layer-condition` which the proof uses, and `M_c ≥ L R₂ M₁`, are lower bounds of `M_c` by numbers
which are chosen before it. -/
theorem IsMinimalOrbit.exists_eventually_isCutConstant (hK : K.IsMinimalOrbit hr hG)
    {Q : ComparisonConstants} (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ a₂ : ℝ, 0 < a₂ ∧ a₂ ≤ K.a₁v ∧
      ∀ᶠ eMc in Filter.atTop, K.IsCutConstant hr hG (K.cutFactor Q Cs) a₂ eMc := by
  obtain ⟨Cs, hCs, a₁, ha₁, ha₁v, hT⟩ := hK.exists_hasTrivialDataBound hQ
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  set k := (L : ℝ) ^ 8 * Q.Cc L * (4 * Cs * K.B₃)
  have hk : 0 ≤ k := by
    have := Q.Cc_nonneg L
    have := K.B₃_nonneg
    positivity
  refine ⟨Cs, hCs, min a₁ (1 / (512 * N) / (k + 1)), lt_min ha₁ (by positivity),
    (min_le_left _ _).trans ha₁v, ?_⟩
  filter_upwards [Q.eventually_layerCondition K.one_lt_L,
    Filter.eventually_ge_atTop (K.eM₁ + K.R₂ + 1)] with eMc hMc he
  rintro C rfl heMc 𝔟 h𝔟 n ℓ P 𝒳 h𝒳 hL V W₀ a ha₀ ha hV
  obtain ⟨⟨r', hr', hG', eMc', heMc', M₁', a₀v', a₁v'⟩, 𝔱, h₁, h₂⟩ := 𝔟
  cases h𝔟
  refine h𝒳.chainCutMember_mem_regularFields hL (K := K) ⟨rfl, ?_⟩ hK hT ha₁v hMc ha₀
    (ha.trans (min_le_left _ _)) ?_ hV
  · obtain ⟨m, rfl⟩ : ∃ m, eMc = m + 1 := ⟨eMc - 1, by omega⟩
    rw [mul_assoc, pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ (K.R₂_mul_M₁_le_pow (by omega))
  · have := (le_div_iff₀ (by positivity)).1 (ha.trans (min_le_right _ _))
    calc (C.L : ℝ) ^ 8 * Q.Cc C.L * (4 * Cs * K.B₃ * a) = a * k := by ring
      _ ≤ a * (k + 1) := by gcongr; linarith
      _ ≤ _ := this

/-- **The numbers of (H3) exist** (Core, `prop:chain-regular`, `sec:constants`), for a connected
`G`: numbers `Q` of `prop:comparison`, which depend on `L` and `G` only; for all numbers `K` at
which `thm:minimiser` holds, `C_s ≥ 1` and `0 < a₂ ≤ a^v_1`; and then every large block size
`M_c`. -/
theorem exists_forall_eventually_isCutConstant [ConnectedSpace G.carrier] (L : ℕ)
    (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ Q : ComparisonConstants, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
      ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ a₂ : ℝ, 0 < a₂ ∧ a₂ ≤ K.a₁v ∧
        ∀ᶠ eMc in Filter.atTop, K.IsCutConstant hr hG (K.cutFactor Q Cs) a₂ eMc :=
  (exists_comparesAt_minimiserConstants L hr hG).imp fun _ hQ K hK ↦
    hK.exists_eventually_isCutConstant (hQ K)

end MinimiserConstants

end WilsonLoop

end CoreLean
