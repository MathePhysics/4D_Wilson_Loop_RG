module

public import CoreLean.WilsonLoop.Core.ChainCutTrivial
public import CoreLean.WilsonLoop.Core.ComparisonNumbers
public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.MinimiserSetting
public import CoreLean.WilsonLoop.Core.PlaquetteComparison
public import CoreLean.WilsonLoop.Core.RegularFieldsLocal
public import CoreLean.WilsonLoop.Core.StepWordExpansion
public import CoreLean.WilsonLoop.Core.TrivialMoveConditions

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

* `Label.AreSmallOld.restrict_mem_regularFields_of_chainCutSeq`: from the cut to the old sequence,
  for a field which is a small move of the trivial one next to the surface; also for a field given
  on one side of the surface and trivial on the other (`lem:inner-regular`,
  `lem:glued-admissible`(i)).
* `plaqDev_spacingMove_one_le`, `norm_current_spacingMove_one_le`: the plaquettes and the current of
  a small move of the trivial field, from the size of the form next to the plaquette or the bond
  (`isFieldOfSize_of_comparisonFieldSize_le`): the Core's `10θ'` and `2θ'`; so the move is regular
  in the layers up to that of the unit (`restrict_spacingMove_one_mem_regularFields`).
* `Label.AreSmallOld.chainCutMember_mem_regularFields`: **`U_{1,2} ∈ 𝔘(C a)`** of the old sequence
  on `W⁺`; `Label.AreSmallOld.restrict_chainCutMember_mem_regularFields`: the same on `𝒴 ∩ W⁺`.
* `MinimiserConstants.IsMinimalOrbit.exists_surfaceNumbers`,
  `MinimiserConstants.exists_forall_eventually_isCutConstant`: the numbers exist, and the conditions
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

/-- **`eq:comparison` bounds the size of the form** (Core, `eq:comparison` and the norm of
`def:evaluation-pairs`(iii)): if the left side of `eq:comparison` for `H`, in the unit `a_n`, is at
most `ρ` at the sites of `X`, then `H` has the size `ρ` at the scale `n` on `X`. -/
theorem isFieldOfSize_of_comparisonFieldSize_le (U : GField G S.size) {H : Form1 N S.size} {ρ : ℝ}
    {n : ℕ} {X : Finset (Site S.size)}
    (hX : ∀ z ∈ X, comparisonFieldSize U H (S.spacing n) z ≤ ρ) :
    IsFieldOfSize S U.toConfig X n ρ H where
  A_le _ hb := (mul_norm_le_comparisonFieldSize U H (S.spacing_pos n).le _ _).trans
    (hX _ (mem_bondsIn.1 hb).1)
  grad_le _ _ _ hp := (sq_mul_norm_Dfw_le_comparisonFieldSize U H (S.spacing_pos n).le _ _ _).trans
    (hX _ (hp (mem_plaqCorners_self _ _ _)))

/-- **The current of a small move of the trivial field** (Core, `eq:current-expansion`,
`eq:current-remainder` at the trivial gauge field, and the covariance of the current): if the left
side of `eq:comparison` for `H`, in the unit `a_n`, is at most `ρ` at the sites of `X`, with
`1536 N ρ ≤ 1`, then the current of `(e^{ia₀H})^w` at an inner bond of `X` is at most `2ρ a_n⁻³`
(`spacing_pow_mul_norm_current_expMul_one_le`). -/
theorem norm_current_spacingMove_one_le [NeZero N] (hG : G.LieInput) {H : Form1 N S.size}
    {hH : ∀ μ x, H μ x ∈ G.lie} {w : Site S.size → G.carrier} {ρ : ℝ} {n : ℕ}
    {X : Finset (Site S.size)}
    (hX : ∀ z ∈ X, comparisonFieldSize (1 : GField G S.size) H (S.spacing n) z ≤ ρ)
    (hρ : 1536 * N * ρ ≤ 1) {b : Fin 4 × Site S.size} (hb : b ∈ innerBondsIn X) :
    ‖current (S.spacing 0 : ℂ) hG ((1 : GField G S.size).spacingMove hH w).toConfig b.1 b.2‖ ≤
      2 * ρ / S.spacing n ^ 3 := by
  have hs := S.spacing_pos n
  have hbX := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1
  rw [le_div_iff₀' (pow_pos hs 3), GField.spacingMove, GField.toConfig_gauge,
    current_gauge_of_mem_carrier _ hG _ fun y ↦ (w y).2, AdF1, G.opNorm_Ad (w _).2,
    GField.toConfig_move_smul _ hH, GField.toConfig_one]
  refine spacing_pow_mul_norm_current_expMul_one_le hG
    (fun μ x ↦ GaugeGroup.lie_subset_lieC (hH μ x)) hρ
    (isFieldOfSize_of_comparisonFieldSize_le 1 hX) hb ((le_add_of_nonneg_left ?_).trans
      ((localisedFieldSize_le_comparisonFieldSize (1 : GField G S.size) H hs.le le_rfl b.2 0 0 0
        b.1).trans (hX _ hbX)))
  positivity

/-- **A small move of the trivial field is regular in the layers up to `q`** (Core, the step "The
hypothesis (H3)" of the proof of `prop:chain-regular`): on a set `T` whose points lie in the domains
`Ω_j` with `j ≤ q` only, the gauge field `(e^{ia₀H})^w` lies in `𝔘_T(α)`, if the left side of
`eq:comparison` for `H`, in the unit `a_q`, is there at most `θ`, `10θ ≤ α` and `1536 N θ ≤ 1`: its
plaquettes are at most `10θ (a₀/a_q)²` and its current is at most `2θ a_q⁻³`. -/
theorem restrict_spacingMove_one_mem_regularFields [NeZero N] {e R : ℕ} {he : e ≤ S.mT}
    {D : DomainSeq S e he R} {hG : G.LieInput} {H : Form1 N S.size} {hH : ∀ μ x, H μ x ∈ G.lie}
    {w : Site S.size → G.carrier} {α θ : ℝ} {q : ℕ} {T : Finset (Site S.size)}
    (hT : ∀ {j x}, x ∈ T → x ∈ D.Ω j → j ≤ q)
    (hsize : ∀ z ∈ T, comparisonFieldSize (1 : GField G S.size) H (S.spacing q) z ≤ θ)
    (hα : 0 ≤ α) (hθ : 1536 * N * θ ≤ 1) (hθα : 10 * θ ≤ α) :
    SupportField.restrict T ((1 : GField G S.size).spacingMove hH w) ∈ regularFields D T hG α := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hθ' : θ ≤ 1 / 512 := by
    by_contra! h
    nlinarith
  refine (restrict_mem_regularFields_iff _).2 ⟨fun j _ p hp ↦ ?_, fun j _ b hb hbj ↦ ?_⟩
  · obtain ⟨-, hpT⟩ := mem_plaquettesIn.1 hp
    have hp₀ := mem_inter.1 (hpT (mem_plaqCorners_self _ _ _))
    refine (plaqDev_spacingMove_one_le (n := q) (fun z hz ↦ hsize z (mem_inter.1 (hpT ?_)).1)
      hθ').trans (mul_le_mul hθα (pow_le_pow_left₀ ?_ ?_ 2) (by positivity) hα)
    · simp only [mem_insert, mem_singleton] at hz
      simp only [plaqCorners, mem_insert, mem_singleton]
      tauto
    · exact div_nonneg (S.spacing_pos 0).le (S.spacing_pos _).le
    · exact div_le_div_of_nonneg_left (S.spacing_pos 0).le (S.spacing_pos j)
        (S.spacing_monotone (hT hp₀.1 hp₀.2))
  · have hbT := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ hb)).1
    have hθ₀ : 0 ≤ θ :=
      (comparisonFieldSize_nonneg _ H (S.spacing_pos _).le b.2).trans (hsize b.2 hbT)
    exact (norm_current_spacingMove_one_le hG hsize hθ hb).trans
      (div_le_div₀ hα (by linarith) (pow_pos (S.spacing_pos j) 3) (pow_le_pow_left₀
        (S.spacing_pos j).le (S.spacing_monotone (hT hbT (mem_bondsIn.1 hbj).1)) 3))

/-! ### The member `U_{1,2}` -/

/-- **The number `C = B₃ max{1, 40 L⁸ C_c C_s}`** with `U_{1,2} ∈ 𝔘(C a)` for data regular with `a`:
`10 L⁸ C_c · 4 C_s B₃` from `eq:cut-trivial` next to the surface, and `B₃` from `thm:minimiser`(i)
away from it.  The Core's `4 C_h C_s B₃ a_⋆`, `C_h = 20 L¹⁰ C_c`, is `40 L¹⁰ C_c C_s B₃ a` for
`a = 2 a_⋆`.  Here `C_c` is `ComparisonConstants.Cc`, and `C_s` the number of `HasTrivialDataBound`;
neither is the number of the same name of `LocalisedBackgroundConstants`. -/
def MinimiserConstants.cutFactor [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
    (K : MinimiserConstants G r L) (Q : ComparisonConstants) (Cs : ℝ) : ℝ :=
  K.B₃ * max 1 (40 * (L : ℝ) ^ 8 * Q.Cc L * Cs)

namespace MinimiserConstants

variable [CompactSpace G.carrier] [NeZero N] {r a : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
  (Q : ComparisonConstants) (Cs : ℝ)

theorem B₃_mul_le_cutFactor_mul (ha : 0 ≤ a) : K.B₃ * a ≤ K.cutFactor Q Cs * a :=
  mul_le_mul_of_nonneg_right (le_mul_of_one_le_right K.B₃_nonneg (le_max_left _ _)) ha

theorem ten_mul_le_cutFactor_mul (ha : 0 ≤ a) :
    10 * ((L : ℝ) ^ 8 * Q.Cc L * (4 * Cs * K.B₃ * a)) ≤ K.cutFactor Q Cs * a := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_right _ _) K.B₃_nonneg) ha)
  ring

end MinimiserConstants

namespace Label.AreSmallOld

variable [CompactSpace G.carrier] [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳)
  {𝔟 : BoundaryParams C G} (hL : 28 ≤ C.L) {K : MinimiserConstants G 𝔟.r C.L}
  {Q : ComparisonConstants} {Cs a₁ a : ℝ} {V W₀ : Data G C.toScales}

omit [CompactSpace G.carrier] in
/-- **From the cut to the old sequence** (Core, the proofs of `prop:chain-regular`, the step "The
hypothesis (H3)", of `lem:inner-regular`, "The units of the old sequence", and of
`lem:glued-admissible`(i)): let `D'` be a sequence whose domains lie in `W` in those of the old one,
and let the gauge field `F` lie in the set `𝔘_S(α)` of a sequence `D` whose domains contain in
`W ∩ S` the common points of those of `D'` and of the cut sequence.  Let the neighbours in `W` of
every site of `W` lie in `S`, or `F` be trivial on the bonds between them (`htriv`).  Let
`F = (e^{ia₀H})^w` on the bonds of `S` within half the width of the surface `∂𝒲₂`, with a form `H`
whose left side of `eq:comparison`, in the unit `a_h`, is there at most `θ`, `10θ ≤ α` and
`1536 N θ ≤ 1`.  Then `F` lies in the set `𝔘_W(α)` of `D'`.

The sites within `½ M R_{h+1} a_{h+1}` of the surface lie in `𝒲₃ \ 𝒲₁`, so in the domains `Ω''_j`
with `j ≤ h` only (`restrict_spacingMove_one_mem_regularFields`).  Off them the old and the cut
sequence have the same domains.

It is used for `U_{1,2}` with the cut sequence, for the configuration on `𝒲₂` continued by `1` with
the inner part of the cut sequence, and for that on `𝒴` with the outer part. -/
theorem restrict_mem_regularFields_of_chainCutSeq {e e' R R' : ℕ} {he : e ≤ C.mT}
    {he' : e' ≤ C.mT} {D : DomainSeq C.toScales e he R} {D' : DomainSeq C.toScales e' he' R'}
    {S W : Finset (Site C.size)} {F : GField G C.size} {α θ : ℝ} (hα : 0 ≤ α)
    (hF : SupportField.restrict S F ∈ regularFields D S 𝔟.hG α)
    (hold : ∀ {j x}, x ∈ W → x ∈ D'.Ω j → x ∈ (h𝒳.chainOldSeq hL).Ω j)
    (hcut : ∀ {j x}, x ∈ W → x ∈ S → x ∈ D'.Ω j → x ∈ cutSeq[h𝒳, hL, 𝔟].Ω j → x ∈ D.Ω j)
    (htriv : ∀ x ∈ W, siteNbhd {x} 1 ∩ W ⊆ S ∨
      EqOnBondsIn (siteNbhd {x} 1 ∩ W) F.toConfig (1 : GField G C.size).toConfig)
    (hθ : 1536 * N * θ ≤ 1) (hθα : 10 * θ ≤ α)
    (hsurf : ∃ (H : Form1 N C.size) (hH : ∀ μ x, H μ x ∈ G.lie) (w : Site C.size → G.carrier),
      EqOnBondsIn (S ∩ ℓ.chainStrip P 𝒳 (chainWidth C n P / 2)) F.toConfig
        ((1 : GField G C.size).spacingMove hH w).toConfig ∧
      ∀ z ∈ S ∩ ℓ.chainStrip P 𝒳 (chainWidth C n P / 2),
        comparisonFieldSize (1 : GField G C.size) H (C.spacing (P.oldOrder n)) z ≤ θ) :
    SupportField.restrict W F ∈ regularFields D' W 𝔟.hG α := by
  have hc := 𝔟.eMc_add_two_le
  have hhalf := minimalDepthBound_add_le_half_chainWidth (n := n) (P := P) hL hc
  have hp : 0 < C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n :=
    Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  refine restrict_mem_regularFields_of_local fun x hxW ↦ ?_
  rcases htriv x hxW with hS | h1
  swap
  · exact ⟨_, _, _, D', W, 1, one_mem_regularFields hα, h1, fun y hy ↦
      ⟨(mem_inter.1 hy).2, fun _ ↦ id⟩⟩
  by_cases hstrip : ∃ y ∈ siteNbhd {x} 1 ∩ W, y ∈ ℓ.chainStrip P 𝒳 (chainWidth C n P / 2 - 2)
  · -- next to the surface the field is a small move of the trivial one
    obtain ⟨y, hy, hyd⟩ := hstrip
    obtain ⟨H, hH, w, heq, hsize⟩ := hsurf
    have hx : siteNbhd {x} 1 ⊆ ℓ.chainStrip P 𝒳 (chainWidth C n P / 2) := fun z hz ↦ by
      have hzx : dinf z x ≤ 1 := by simpa [mem_siteNbhd] using hz
      have hyx : dinf x y ≤ 1 := by
        rw [dinf_comm]
        simpa [mem_siteNbhd] using (mem_inter.1 hy).1
      have := mem_chainStrip_of_dinf_le hyd ((dinf_triangle z x y).trans (add_le_add hzx hyx))
      rwa [show 1 + 1 + (chainWidth C n P / 2 - 2) = chainWidth C n P / 2 by omega] at this
    have hsub : siteNbhd {x} 1 ∩ W ⊆ S ∩ ℓ.chainStrip P 𝒳 (chainWidth C n P / 2) :=
      subset_inter hS (inter_subset_left.trans hx)
    exact ⟨_, _, _, D', siteNbhd {x} 1 ∩ W, _, restrict_spacingMove_one_mem_regularFields
      (fun hz hzj ↦ h𝒳.le_oldOrder_of_mem_chainCollar hL (h𝒳.chainStrip_subset_chainCollar
        (Nat.div_le_self _ _) (hx (mem_inter.1 hz).1)) (hold (mem_inter.1 hz).2 hzj))
      (fun z hz ↦ hsize z (hsub hz)) hα hθ hθα, heq.mono hsub, fun z hz ↦ ⟨hz, fun _ ↦ id⟩⟩
  · -- elsewhere the domains of the old and of the cut sequence agree
    push Not at hstrip
    exact ⟨_, _, _, D, S, F, hF, fun _ _ ↦ rfl, fun y hy ↦ ⟨hS hy, fun j hyj ↦
      hcut (mem_inter.1 hy).2 (hS hy) hyj (mem_chainCutΩ_of_notMem_chainStrip 𝔟.M₁_le (by omega)
        (hold (mem_inter.1 hy).2 hyj) (by omega) (hstrip y hy))⟩⟩

/-- **`U_{1,2}` lies in the set `𝔘(C a)` of the old sequence on `W⁺`** (Core, (H3) of
`prop:chain-regular`, the proof step "The hypothesis (H3)"), for data `𝖵^c` regular on the cut
sequence with a constant `0 ≤ a ≤ a₁`, `C = B₃ max{1, 40 L⁸ C_c C_s}` (`cutFactor`), and
`1536 N θ ≤ 1` for `θ = L⁸ C_c · 4 C_s B₃ a`.

Next to the surface `U_{1,2}` is a small move of the trivial field (`eq:cut-trivial`), for the cut
sequence `thm:minimiser`(i) gives `B₃ a`, and `restrict_mem_regularFields_of_chainCutSeq`
applies. -/
theorem chainCutMember_mem_regularFields (h : 𝔟.IsOfMinimiser K)
    (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hT : K.HasTrivialDataBound 𝔟.hr 𝔟.hG Q Cs a₁)
    (ha₁ : a₁ ≤ K.a₁v) (hQ : Q.LayerCondition C.L 𝔟.eMc) (ha₀ : 0 ≤ a) (ha : a ≤ a₁)
    (hθ : 1536 * N * ((C.L : ℝ) ^ 8 * Q.Cc C.L * (4 * Cs * K.B₃ * a)) ≤ 1)
    (hV : IsRegularData 𝔟.hr cutSeq[h𝒳, hL, 𝔟] ℓ.supportPlus (ℓ.chainCutData P 𝒳 V W₀) a) :
    h𝒳.chainCutMember 𝔟 hL V W₀ ∈
      regularFields (h𝒳.chainOldSeq hL) ℓ.supportPlus 𝔟.hG (K.cutFactor Q Cs * a) := by
  obtain ⟨H, hH, w, heq, -, -, hsize⟩ :=
    h𝒳.exists_chainCutMember_eq_spacingMove_one hL h hK hT ha₁ hQ ha₀ ha hV
  have hreg : h𝒳.chainCutMember 𝔟 hL V W₀ ∈
      regularFields cutSeq[h𝒳, hL, 𝔟] ℓ.supportPlus 𝔟.hG (K.cutFactor Q Cs * a) := by
    have hUn := h.minimiserUniquenessHyp_chainCutSeq hK h𝒳 hL
    rw [chainCutMember, hUn.measurableAxialMinimiser_eq]
    exact regularFields_mono (K.B₃_mul_le_cutFactor_mul Q Cs ha₀)
      (hUn.axialMinimiser_mem_regularFields _ ha₀ (h.a₁v_eq.symm ▸ ha.trans ha₁) hV)
  have key := h𝒳.restrict_mem_regularFields_of_chainCutSeq hL (𝔟 := 𝔟)
    (F := (h𝒳.chainCutMember 𝔟 hL V W₀).extend 1) (D := cutSeq[h𝒳, hL, 𝔟])
    (D' := h𝒳.chainOldSeq hL)
    ((mul_nonneg K.B₃_nonneg ha₀).trans (K.B₃_mul_le_cutFactor_mul Q Cs ha₀))
    (by rwa [SupportField.restrict_extend]) (fun _ ↦ id) (fun _ _ _ ↦ id)
    (fun _ _ ↦ .inl inter_subset_right) hθ (K.ten_mul_le_cutFactor_mul Q Cs ha₀)
    ⟨H, hH, w, fun b hb ↦ ?_, fun z hz ↦ hsize z (mem_inter.1 hz).2⟩
  · rwa [SupportField.restrict_extend] at key
  · refine congrArg Subtype.val (congrFun heq ⟨b, bondsIn_mono (fun z hz ↦ ?_) hb⟩)
    exact mem_inter.2 ⟨h𝒳.chainStrip_subset_chainCollar (Nat.div_le_self _ _) (mem_inter.1 hz).2,
      (mem_inter.1 hz).1⟩

/-- **`U_{1,2}` on `𝒴 ∩ W⁺` lies in the set `𝔘(C a)` of the old sequence**, with any background:
the restriction of `chainCutMember_mem_regularFields`, for the outer member `U_1`. -/
theorem restrict_chainCutMember_mem_regularFields (h : 𝔟.IsOfMinimiser K)
    (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) (hT : K.HasTrivialDataBound 𝔟.hr 𝔟.hG Q Cs a₁)
    (ha₁ : a₁ ≤ K.a₁v) (hQ : Q.LayerCondition C.L 𝔟.eMc) (ha₀ : 0 ≤ a) (ha : a ≤ a₁)
    (hθ : 1536 * N * ((C.L : ℝ) ^ 8 * Q.Cc C.L * (4 * Cs * K.B₃ * a)) ≤ 1)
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

/-- Apply (H3) of Core `prop:chain-regular` at the numbers of the stages.  The underlying
`IsCutConstant` also applies to boundary parameters given independently of any stages. -/
theorem IsCutConstant.chainCutMember_mem_regularFields {Cu a₂ : ℝ} {eMc : ℕ}
    (h : K.IsCutConstant hr hG Cu a₂ eMc) {C : CubeSystem} {𝔫 : StageNumbers C G}
    (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc)
    {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {V W₀ : Data G C.toScales} {a : ℝ}
    (ha : 0 ≤ a) (ha₂ : a ≤ a₂) (hV : IsRegularData 𝔫.cubeTest.hr
      cutSeq[h𝒳, hL, 𝔫.toBoundaryParams] ℓ.supportPlus (ℓ.chainCutData P 𝒳 V W₀) a) :
    h𝒳.chainCutMember 𝔫.toBoundaryParams hL V W₀ ∈
      regularFields (h𝒳.chainOldSeq hL) ℓ.supportPlus 𝔫.cubeTest.hG (Cu * a) :=
  h h𝔫.L_eq h𝔫.eMc_le_mT 𝔫.toBoundaryParams h𝔫.cubeTest_eq h𝒳 hL ha ha₂ hV

/-- **The numbers of the surface step** (Core, `prop:chain-regular`, `sec:constants`): where
`thm:minimiser` holds at `K` and `prop:comparison` at `Q`, there are `C_s ≥ 1` and
`0 < a₂ ≤ a^v_1` for which the bound of a minimiser with trivial data holds
(`HasTrivialDataBound`), and is small, `1536 N θ ≤ 1` for `θ = L⁸ C_c · 4 C_s B₃ a`, `a ≤ a₂`; and
at every large block size `M_c` the numbers formed with `K` and `M_c` are those of `thm:minimiser`,
with the conditions of `eq:layer-condition`.  The latter, and `M_c ≥ L R₂ M₁`, are lower bounds of
`M_c` by numbers which are chosen before it. -/
theorem IsMinimalOrbit.exists_surfaceNumbers (hK : K.IsMinimalOrbit hr hG)
    {Q : ComparisonConstants} (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ a₂ : ℝ, 0 < a₂ ∧ a₂ ≤ K.a₁v ∧ K.HasTrivialDataBound hr hG Q Cs a₂ ∧
      (∀ a, 0 ≤ a → a ≤ a₂ → 1536 * N * ((L : ℝ) ^ 8 * Q.Cc L * (4 * Cs * K.B₃ * a)) ≤ 1) ∧
      ∀ᶠ eMc in Filter.atTop, Q.LayerCondition L eMc ∧ L * K.R₂ * K.M₁ ≤ L ^ eMc := by
  obtain ⟨Cs, hCs, a₁, ha₁, ha₁v, hT⟩ := hK.exists_hasTrivialDataBound hQ
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  set k := (L : ℝ) ^ 8 * Q.Cc L * (4 * Cs * K.B₃)
  have hk : 0 ≤ k := by
    have := Q.Cc_nonneg L
    have := K.B₃_nonneg
    positivity
  refine ⟨Cs, hCs, min a₁ (1 / (1536 * N) / (k + 1)), lt_min ha₁ (by positivity),
    (min_le_left _ _).trans ha₁v, ?_, fun a ha₀ ha ↦ ?_, ?_⟩
  · intro S e he R _ D hD heM₁ W V a ha₀ ha
    exact hT D hD W ha₀ (ha.trans (min_le_left _ _))
  · have := (le_div_iff₀ (by positivity)).1 (ha.trans (min_le_right _ _))
    rw [← le_div_iff₀' (by positivity)]
    calc (L : ℝ) ^ 8 * Q.Cc L * (4 * Cs * K.B₃ * a) = a * k := by ring
      _ ≤ a * (k + 1) := by gcongr; linarith
      _ ≤ _ := this
  · filter_upwards [Q.eventually_layerCondition K.one_lt_L,
      Filter.eventually_ge_atTop (K.eM₁ + K.R₂ + 1)] with eMc hMc he
    obtain ⟨m, rfl⟩ : ∃ m, eMc = m + 1 := ⟨eMc - 1, by omega⟩
    refine ⟨hMc, ?_⟩
    rw [mul_assoc, pow_succ, mul_comm]
    exact Nat.mul_le_mul_right _ (K.R₂_mul_M₁_le_pow (by omega))

/-- **The numbers of (H3) at given numbers of `prop:comparison`**: where `thm:minimiser` holds at
`K` and `prop:comparison` at `Q`, there are `C_s ≥ 1` and `0 < a₂ ≤ a^v_1` with `U_{1,2} ∈ 𝔘(C a)`
for data regular with `a ≤ a₂`, at every large block size `M_c` (`exists_surfaceNumbers`). -/
theorem IsMinimalOrbit.exists_eventually_isCutConstant (hK : K.IsMinimalOrbit hr hG)
    {Q : ComparisonConstants} (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ a₂ : ℝ, 0 < a₂ ∧ a₂ ≤ K.a₁v ∧
      ∀ᶠ eMc in Filter.atTop, K.IsCutConstant hr hG (K.cutFactor Q Cs) a₂ eMc := by
  obtain ⟨Cs, hCs, a₂, ha₂, ha₂v, hT, hθ, hev⟩ := hK.exists_surfaceNumbers hQ
  refine ⟨Cs, hCs, a₂, ha₂, ha₂v, hev.mono ?_⟩
  rintro eMc ⟨hMc, hRM⟩ C rfl heMc 𝔟 h𝔟 n ℓ P 𝒳 h𝒳 hL V W₀ a ha₀ ha hV
  obtain ⟨⟨r', hr', hG', eMc', heMc', M₁', a₀v', a₁v'⟩, 𝔱, h₁, h₂⟩ := 𝔟
  cases h𝔟
  exact h𝒳.chainCutMember_mem_regularFields hL (K := K) ⟨rfl, hRM⟩ hK hT ha₂v hMc ha₀ ha
    (hθ a ha₀ ha) hV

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
