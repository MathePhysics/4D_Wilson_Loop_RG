module

public import CoreLean.WilsonLoop.Core.ChainFirstAdmissible
public import CoreLean.WilsonLoop.Core.ChainOuterDomain
public import CoreLean.WilsonLoop.Core.ChainSecondBoundary
public import CoreLean.WilsonLoop.Core.DomainFirstField
public import CoreLean.WilsonLoop.Core.PairFrameGauge
public import CoreLean.WilsonLoop.Core.RegularFieldFrame
public import CoreLean.WilsonLoop.Core.UnitSizeLayers

/-!
# The second field of the chain is defined at the frame of the first configuration

`lem:first-frame-admissible`(iii) of the Core: the pair `(W₃, J(W₃))` of the first configuration,
`W₃ = e^{ia₀𝔶₃}W₀`, over the reference field `U` is an argument of `lem:argument-admissible`(ii) in the
units of the new sequence, and the walks of the second field belong to the outer part of the cut
sequence, whose domains are smaller.  These walks read the pair within `M_c a₀` of the support `W`
only, where the pair is known with the neighbourhoods of its sites, since `W'` has one more layer of
cubes of the side `M a₀`.

## Main definitions

* `FlowBase.movedPairOn`: the pair `(W, J(W))` of a move `W = e^{ia₀𝔶}W₀` of a base on a set.
* `FlowBase.movedForms`: the forms of its second entry with respect to `W`.
* `Label.AreSmallOld.secondFieldRegion`: the sites at which the second field reads the pair.

## Main statements

* `Label.isWalkSupport_siteNbhd_support`: the walks around a set in `W` read within `L^e a₀` of `W`.
* `IsBaseRep.isRegularArgument_movedPairOn`: the pair of a move of a base is a regular argument.
* `Label.AreSmallOld.isCubeFieldDefined_pairFrame`: `lem:first-frame-admissible`(iii).

## References

* Core `lem:first-frame-admissible`, `lem:argument-admissible`(ii), `def:chain-fields`,
  `def:chain-entries`, `def:support`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks CubeGrid Lattices SeqDom SequenceIndex Transports WalkFamilies

/-! ### The sites which the walks read -/

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-- **The walks around a set in the support `W` read their pair within `L^e a₀` of `W`** (Core, the
remark after `def:chain-fields`), for a sequence of the block size `L^e` whose first domain lies in
that of the label: a sharper form of `Label.isWalkSupport_toTorus`. -/
theorem isWalkSupport_siteNbhd_support {e : ℕ} {he : e ≤ C.mT} (D : DomainSeq C.toScales e he 27)
    (hD1 : D.Ω 1 ⊆ ℓ.Ω 1) {A : Finset (Site C.size)} (hA : A ⊆ ℓ.support)
    {mw RW : ℕ} (hM : (24 + 2 * RW) * C.L ^ mw * C.L ≤ C.L ^ e) :
    IsWalkSupport D.toSeqDom n mw RW (C.toTorus A)
      {x | x.cast D.size_eq_N0.symm ∈ siteNbhd ℓ.support (C.L ^ e)} := by
  have hr (j : ℕ) : 2 * ((RW : ℝ) + 12) * (((C.L ^ mw : ℕ) : ℝ) * sp C.L C.k j) =
      (((24 + 2 * RW) * C.L ^ mw : ℕ) : ℝ) * sp C.L C.k j := by
    push_cast
    ring
  refine ⟨fun x v hv h ↦ ?_, fun j hj hjn x v hv h ↦ ?_⟩
  · rw [D.ef_eq_emb] at h
    obtain ⟨y, hy, hxy⟩ := Scales.exists_dinf_le_of_mem_toTorus hv (h.trans (hr 0).le)
    exact mem_siteNbhd.2 ⟨y, hA hy, hxy.trans ((Nat.le_mul_of_pos_right _ C.L_pos).trans hM)⟩
  · have hn : 1 ≤ n := hj.trans hjn
    rcases Nat.eq_or_lt_of_le hj with rfl | hj2
    · rw [D.ef_eq_emb] at h
      obtain ⟨y, hy, hxy⟩ := Scales.exists_dinf_le_of_mem_toTorus
        (r := (24 + 2 * RW) * C.L ^ mw * C.L) hv (h.trans ((hr 1).trans (by
          rw [sp_succ]
          push_cast
          ring)).le)
      exact mem_siteNbhd.2 ⟨y, ℓ.Ω_one_subset_support hn (hD1 hy), hxy.trans hM⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h2 : D.toSeqDom.ef x ∈ D.toSeqDom.Ω 1 := by
        refine mem_Ω_one_of_dist (by omega) (hjn.trans ℓ.ord_le) hv (h.trans ?_)
        change _ ≤ ((27 * C.L ^ e : ℕ) : ℝ) * sp C.L C.k i
        refine (hr (i + 1)).le.trans ?_
        rw [sp_succ, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Lattices.sp_pos C.L_pos i).le
        exact_mod_cast hM.trans (Nat.le_mul_of_pos_left _ (by norm_num))
      have h3 : x.cast D.size_eq_N0.symm ∈ D.Ω 1 := Scales.emb_mem_toTorus.1
        ((iff_of_eq (congrArg (· ∈ C.toTorus (D.Ω 1)) (D.ef_eq_emb x))).1 h2)
      exact mem_siteNbhd.2 ⟨_, ℓ.Ω_one_subset_support hn (hD1 h3), by rw [dinf_self]; exact Nat.zero_le _⟩

end Label

/-! ### The pair of a move of a base -/

section Move

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

/-- **The pair `(W, J(W))` of a move `W = e^{ia₀𝔶}W₀` of a base on the bonds of `Q`** (Core,
`def:chain-entries`(i)), the second entry at the interior bonds. -/
def FlowBase.movedPairOn (B : FlowBase N S) (hG : G.LieInput) (y : Form1 N S.size)
    (Q : Finset (Site S.size)) : PairOn N Q where
  U b := expMul (S.spacing 0 : ℂ) y B.config b.1.1 b.1.2
  J b := if b.1 ∈ innerBondsIn Q then
    current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y B.config) b.1.1 b.1.2 else 0

/-- **The forms of the current of `W = e^{ia₀𝔶}W₀` with respect to `W`** (Core,
`def:chain-entries`(i), `lem:argument-admissible`(ii)), from forms `F` over the reference field: those
of the frame of the pair on `Q`, read on `X`. -/
def FlowBase.movedForms (B : FlowBase N S) (hG : G.LieInput) (y : Form1 N S.size)
    (Q X : Finset (Site S.size)) (F : SecondEntryForms N S.size) : SecondEntryForms N S.size where
  K := ((B.movedPairOn hG y Q).frame (S.spacing 0 : ℂ) F X).K
  ψ := ((B.movedPairOn hG y Q).frame (S.spacing 0 : ℂ) F X).ψ
  p := ((B.movedPairOn hG y Q).frame (S.spacing 0 : ℂ) F X).p

variable {e R e' R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'}
  {hG : G.LieInput}

/-- **The pair of a move of a base is an argument over the reference field** (Core,
`lem:first-frame-admissible`(i), (ii)), on a set `Q` such that the sites within the unit of every site
of `Q` lie in `Y'`: the form is `A'₃ = a₀⁻¹Ψ(a₀𝔶, a₀𝐒₀)`, of the size `5(ν + τ₀)`, and the forms of the
second entry are those of `J(W₀)` and of the move, of the size `γ₀ + C₂₆ν`. -/
theorem IsBaseRep.isRegularArgument_movedPairOn [NeZero N] {βd τ₀ t ν γ₀ : ℝ} {V : SupportField G 𝔖.X}
    {B : FlowBase N S} (h : IsBaseRep 𝔖 hG βd τ₀ (V.extend 1).toConfig B.form B.config)
    (hGc : G.carrier ≤ G.complexified) (hRM : S.L ≤ R * S.L ^ e) (ht : 0 ≤ t)
    (hV : V ∈ regularFields 𝔖.D 𝔖.X hG t) (hβ₀ : 0 ≤ βd) (hβ₁ : βd ≤ 1)
    (hsmall : 512 * (S.L : ℝ) ^ 2 * Real.sqrt N * (t + τ₀ + ν) ≤ 1) (hντ : ν + τ₀ ≤ 1 / 16)
    {n : ℕ} {Q : Finset (Site S.size)}
    (hQ : ∀ x ∈ Q, ∀ x', d1 x x' ≤ S.L ^ 𝔖.D.toDomSeq.sc x → x' ∈ 𝔖.Y) {y : Form1 N S.size}
    (hyc : ∀ b ∈ bondsIn 𝔖.X, y b.1 b.2 ∈ G.lieC)
    (hy : ∀ x ∈ 𝔖.Y, unitNorm (V.extend 1).toConfig y (𝔖.D.spacingAt x) x ≤ ν)
    (hh : ∀ x ∈ Q, 𝔖.unitHolder βd (V.extend 1).toConfig y x ≤ ν)
    {F₀ : SecondEntryForms N S.size}
    (hF₀ : F₀.IsFormOf G (S.spacing 0 : ℂ) (V.extend 1).toConfig Q
      fun b ↦ current (S.spacing 0 : ℂ) hG B.config b.1.1 b.1.2)
    (hs₀ : F₀.IsOfUnitSizeOn 𝔖.D (V.extend 1).toConfig Q βd γ₀) (Z : Finset (Site S.size)) :
    𝔖.D.IsRegularArgument hG n βd t (5 * (ν + τ₀)) (γ₀ + 5125 * N * ν) Z (B.movedPairOn hG y Q)
      (SupportField.restrict Q (V.extend 1)) (movedForm (S.spacing 0) y B.form)
      (F₀ + .ofMove (S.spacing 0 : ℂ) hG (V.extend 1).toConfig B.config y) := by
  have hQY : Q ⊆ 𝔖.Y := fun x hx ↦ hQ x hx x (by simp [d1_self])
  have hQX : Q ⊆ 𝔖.X := hQY.trans 𝔖.Y_subset_X
  have hU : EqOnBondsIn Q (V.extend 1).toConfig
      ((SupportField.restrict Q (V.extend 1)).extend 1).toConfig :=
    (SupportField.eqOnBondsIn_toConfig_extend_restrict Q (V.extend 1) 1).symm
  have hmove {x : Site S.size} (hx : x ∈ Q) := h.movedForm_isMove (y := y) (s := ν) hντ hyc hy (hQY hx)
  have hF : (F₀ + .ofMove (S.spacing 0 : ℂ) hG (V.extend 1).toConfig B.config y).IsFormOf G
      (S.spacing 0 : ℂ) (V.extend 1).toConfig Q
        fun b ↦ current (S.spacing 0 : ℂ) hG (expMul (S.spacing 0 : ℂ) y B.config) b.1.1 b.1.2 :=
    h.isFormOf_add_ofMove hGc hQX (fun b hb ↦ hyc b (bondsIn_mono hQX hb)) hF₀
  have hs : (F₀ + .ofMove (S.spacing 0 : ℂ) hG (V.extend 1).toConfig B.config y).IsOfUnitSizeOn 𝔖.D
      (V.extend 1).toConfig Q βd (γ₀ + 5125 * N * ν) :=
    h.isOfUnitSizeOn_add_ofMove hGc hRM ht hV hβ₀ hβ₁ hsmall hQ (fun x hx ↦ hy x (hQY hx)) hh
      (fun b hb ↦ hyc b (bondsIn_mono hQX hb)) hs₀
  have hVc (b : Fin 4 × Site S.size) : (V.extend 1).toConfig b.1 b.2 ∈ G.complexified :=
    hGc ((V.extend 1).isGField_toConfig b.1 b.2)
  refine
    { regular := SupportField.restrict_mem_regularFields hV hQX
      eq := fun b ↦ ?_
      form_mem := fun b hb ↦ (hmove (mem_bondsIn.1 hb).1).2.1 b.1
      form_le := fun x _ μ hb ↦ ?_
      grad_le := fun x _ μ ν' hp ↦ ?_
      J_mem := fun b ↦ ?_
      forms := ?_
      size := fun m hm ↦ (hs.congr hU).isOfSizeOn_layerOf hβ₀ n m hm }
  · have h₁ := (hmove (mem_bondsIn.1 b.2).1).1 b.1.1
    have h₂ : (V.extend 1).toConfig b.1.1 b.1.2 =
        (SupportField.restrict Q (V.extend 1) b : Matrix.GeneralLinearGroup (Fin N) ℂ) := rfl
    change expMul (S.spacing 0 : ℂ) y B.config b.1.1 b.1.2 = _
    rw [h₁, ← h₂]
    rfl
  · have hx : x ∈ Q := (mem_bondsIn.1 hb).1
    have ha : 0 ≤ 𝔖.D.spacingAt x := (𝔖.D.spacingAt_pos x).le
    have h₁ := (hmove hx).2.2
    unfold unitNorm at h₁
    have h₂ := mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (fun μ ↦ movedForm (S.spacing 0) y B.form μ x) μ) ha
    have h₃ : 0 ≤ 𝔖.D.spacingAt x ^ 2 * ‖fun i ↦ gradU (S.spacing 0 : ℂ) (V.extend 1).toConfig
      (movedForm (S.spacing 0) y B.form) i x‖ := by positivity
    linarith only [h₁, h₂, h₃]
  · have hx : x ∈ Q := hp (by simp [plaqCorners])
    have hx' : x + unit S.size μ ∈ Q := hp (by simp [plaqCorners])
    have ha : 0 ≤ 𝔖.D.spacingAt x := (𝔖.D.spacingAt_pos x).le
    have h₁ := (hmove hx).2.2
    unfold unitNorm at h₁
    have h₂ := mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ)
      (V.extend 1).toConfig (movedForm (S.spacing 0) y B.form) i x) (μ, ν')) (pow_nonneg ha 2)
    have h₃ : 0 ≤ 𝔖.D.spacingAt x * ‖fun μ ↦ movedForm (S.spacing 0) y B.form μ x‖ := by positivity
    have h₄ : Dfw (S.spacing 0 : ℂ) ((SupportField.restrict Q (V.extend 1)).extend 1).toConfig μ
        (movedForm (S.spacing 0) y B.form ν') x =
          gradU (S.spacing 0 : ℂ) (V.extend 1).toConfig (movedForm (S.spacing 0) y B.form) (μ, ν') x := by
      simp only [gradU, Dfw, hU (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)]
    rw [h₄]
    linarith only [h₁, h₂, h₃]
  · simp only [FlowBase.movedPairOn]
    split_ifs with hb
    · classical
      obtain ⟨W, hW⟩ : ∃ W : Config N S.size, W = fun μ x ↦ if (μ, x) ∈ bondsIn Q then
        expMul (S.spacing 0 : ℂ) y B.config μ x else 1 := ⟨_, rfl⟩
      have hWQ : EqOnBondsIn Q (expMul (S.spacing 0 : ℂ) y B.config) W := fun b' hb' ↦ by
        rw [hW]
        exact (ite_eq_left hb').symm
      have hWc (μ : Fin 4) (x : Site S.size) : W μ x ∈ G.complexified := by
        rw [hW]
        dsimp only
        split_ifs with hb'
        · have hx : x ∈ Q := (mem_bondsIn.1 hb').1
          rw [(hmove hx).1 μ]
          exact G.complexified.mul_mem
            (expU_I_mul_smul_mem_complexified hG _ ((hmove hx).2.1 μ)) (hVc (μ, x))
        · exact one_mem _
      rw [current_congr_of_eqOnBondsIn (S.spacing 0 : ℂ) hG hWQ hb]
      exact current_mem_lieC (S.spacing 0 : ℂ) hG hWc b.1.1 b.1.2
    · exact (G.lieCSubmodule hG).zero_mem
  · have h₁ := SecondEntryForms.IsFormOf.congr hU hF
    exact
      { K_mem := h₁.K_mem
        K_antisymm := h₁.K_antisymm
        ψ_mem := h₁.ψ_mem
        p_mem := h₁.p_mem
        eq := fun b hb ↦ (ite_eq_left hb).trans (h₁.eq b hb) }

end Move

/-! ### The frame of the first configuration -/

namespace Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)

variable (ℓ) in
/-- **The sites at which the second field reads its pair** (Core, `lem:first-frame-admissible`(iii)):
the cubes of the side `M_c a_n` about those of `Y⁻`, within `M_c a₀` of the support `W`. -/
def secondFieldRegion (𝔟 : BoundaryParams C G) (Y : Finset (C.pi n ℓ.ord_le).Idx) :
    Finset (Site C.size) :=
  (C.grid (𝔟.eMc + n) (CubeSystem.le_of_le_k ℓ.ord_le 𝔟.eMc_le_eM)).enlargeSites 1
    ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) ∩ siteNbhd ℓ.support (C.L ^ 𝔟.eMc)

include h𝒳 in
omit [NeZero N] [CompactSpace G.carrier] in
/-- **The sites within the unit of a site of this set lie in `Y ∩ (W' ∪ 𝒵)`**, in the units of the
new sequence. -/
theorem mem_firstSetting_Y_of_mem_secondFieldRegion (𝔟 : BoundaryParams C G)
    {Y : Finset (C.pi n ℓ.ord_le).Idx} {x x' : Site C.size} (hx : x ∈ secondFieldRegion ℓ 𝔟 Y)
    (hd : d1 x x' ≤ C.L ^ (h𝒳.chainNewSeq hL).toDomSeq.sc x) :
    x' ∈ (h𝒳.firstSetting 𝔟 hL ((C.pi n ℓ.ord_le).unionSites Y)).Y := by
  obtain ⟨hxY, hxW⟩ := mem_inter.1 hx
  have hpos : 0 < C.L ^ 𝔟.eMc := Nat.pow_pos C.L_pos
  have hM : C.L ^ 𝔟.eMc + 1 ≤ C.M := by
    have h := C.pow_eMc_le_M hL 𝔟.eMc_add_two_le
    omega
  have hd' : dinf x' x ≤ C.L ^ (h𝒳.chainNewSeq hL).toDomSeq.sc x := by
    rw [dinf_comm]
    exact (dinf_le_d1 x x').trans hd
  have hsc : (h𝒳.chainNewSeq hL).toDomSeq.sc x ≤ n :=
    (h𝒳.chainNewSeq hL).sc_le_of_notMem (by simp [chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL)])
  have hen : 𝔟.eMc + n ≤ C.mT + C.k := CubeSystem.le_of_le_k ℓ.ord_le 𝔟.eMc_le_eM
  have hside : (C.grid (𝔟.eMc + n) hen).side = C.L ^ 𝔟.eMc * C.L ^ n := pow_add _ _ _
  refine mem_inter.2 ⟨?_, ?_⟩
  · refine CubeGrid.enlargeSites_unionSites_subset_iff.2 (subset_refl (Cubes.shrink 1 Y)) ?_
    obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 (CubeGrid.enlargeSites_subset_siteNbhd _ 1 _ hxY)
    refine (C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨w, hw, ?_⟩)
    have h₁ : C.L ^ (h𝒳.chainNewSeq hL).toDomSeq.sc x ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hsc
    have h₂ := Nat.mul_le_mul_right (C.L ^ n) (C.pow_eMc_le_M hL 𝔟.eMc_add_two_le)
    have h₃ : C.L ^ n ≤ C.L ^ 𝔟.eMc * C.L ^ n := Nat.le_mul_of_pos_left _ hpos
    have h₄ := dinf_triangle x' x w
    rw [mul_assoc] at h₂
    rw [hside] at hxw
    rw [mul_one, C.pi_side]
    omega
  · rcases Nat.eq_zero_or_pos ((h𝒳.chainNewSeq hL).toDomSeq.sc x) with h0 | h0
    · rw [h0, pow_zero] at hd'
      obtain ⟨w, hw, hxw⟩ := mem_siteNbhd.1 hxW
      have h₄ := dinf_triangle x' x w
      exact mem_union_left _ (ℓ.mem_linkSupport_of_dinf_le_of_mem_support hw (by omega))
    · exact h𝒳.mem_linkSupport_union_of_mem_chainNewSeq hL (e' := 0)
        (by have := C.eM₂_add_two_le; omega) h0 ((h𝒳.chainNewSeq hL).toDomSeq.sc_le x)
        ((DomainSeq.mem_toDomSeq_Ω _).1 ((h𝒳.chainNewSeq hL).toDomSeq.mem_sc x))
        (hd'.trans_eq (by rw [pow_zero, one_mul]))

variable {h𝒳 hL} {𝔟 : BoundaryParams C G} {Y : Finset (C.pi n ℓ.ord_le).Idx}

/-- The setting of the new sequence and the domain `Y₃`. -/
local notation "𝔖₃" => firstSetting h𝒳 𝔟 hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- **The second field is defined at the frame of the first configuration** (Core,
`lem:first-frame-admissible`(iii)): let `W₀` be a base with the constant `τ₀` over a reference field
with the constant `t`, and `𝔶` a field with `N(𝔶; x), [𝔶]_β(x) ≤ ν₃` on `Y₃ ∩ (W' ∪ 𝒵)`; let the current
of `W₀` have forms with numbers of at most `γ₀` where the second field reads the pair, and let the
families of the second field admit arguments of the sizes `t`, `5(ν₃ + τ₀)`, `γ₀ + C₂₆ν₃`. Then the
frame `(W₃, J(W₃), k)`, `W₃ = e^{ia₀𝔶}W₀`, satisfies the conditions of `prop:parameter-field` for the outer
part of the cut sequence on the cubes of `Y₃⁻`. -/
theorem isCubeFieldDefined_pairFrame [ConnectedSpace G.carrier] {K : ArgumentNumbers} {hG : G.LieInput}
    (hK : K.Supplies hG C.L) {βd τ₀ t ν₃ γ₀ κ : ℝ} {V : SupportField G (𝔖₃).X} {B : FlowBase N C.toScales}
    (hB : IsBaseRep 𝔖₃ hG βd τ₀ (V.extend 1).toConfig B.form B.config)
    (hGc : G.carrier ≤ G.complexified) (hV : V ∈ regularFields (𝔖₃).D (𝔖₃).X hG t)
    (hβ₀ : 0 ≤ βd) (hsmall : 512 * (C.L : ℝ) ^ 2 * Real.sqrt N * (t + τ₀ + ν₃) ≤ 1)
    (hντ : ν₃ + τ₀ ≤ 1 / 16) {y : Form1 N C.size}
    (hyc : ∀ b ∈ bondsIn (𝔖₃).X, y b.1 b.2 ∈ G.lieC)
    (hy : ∀ x ∈ (𝔖₃).Y, unitNorm (V.extend 1).toConfig y ((𝔖₃).D.spacingAt x) x ≤ ν₃)
    (hh : ∀ x ∈ (𝔖₃).Y, (𝔖₃).unitHolder βd (V.extend 1).toConfig y x ≤ ν₃)
    {F₀ : SecondEntryForms N C.size}
    (hF₀ : F₀.IsFormOf G (C.spacing 0 : ℂ) (V.extend 1).toConfig (secondFieldRegion ℓ 𝔟 Y)
      fun b ↦ current (C.spacing 0 : ℂ) hG B.config b.1.1 b.1.2)
    (hs₀ : F₀.IsOfUnitSizeOn (𝔖₃).D (V.extend 1).toConfig (secondFieldRegion ℓ 𝔟 Y) βd γ₀)
    {eW : ℕ} {hw : eW ≤ 𝔟.eMc}
    {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom hG C.eM n κ}
    (hE : K.AdmitsArguments outerSeq[h𝒳, hL, 𝔟] E βd t (5 * (ν₃ + τ₀)) (γ₀ + 5125 * N * ν₃))
    (hΩD : E.ΩD = outerDomain ℓ P.toOperationParams 𝒳)
    (hroom : (24 + 2 * E.RW) * C.L ^ eW * C.L ≤ C.L ^ 𝔟.eMc)
    {A₀ : Finset (C.pi n ℓ.ord_le).Idx} (hA₀ : A₀ ⊆ Cubes.shrink 1 Y)
    {s : (C.pi n ℓ.ord_le).Idx → ℂ} (hs : CubeSystem.IsCubeParameters κ A₀ (Cubes.shrink 1 Y) s)
    (k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E A₀ s
      (B.pairFrame y k (B.movedForms hG y (secondFieldRegion ℓ 𝔟 Y)
        ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y))
        (F₀ + .ofMove (C.spacing 0 : ℂ) hG (V.extend 1).toConfig B.config y))) (Cubes.shrink 1 Y) := by
  have hRM : C.L ≤ 27 * C.L ^ C.eM := by
    have h := Nat.le_self_pow (n := C.eM) (by have := 𝔟.eMc_add_two_le; omega) C.L
    omega
  have harg : (𝔖₃).D.IsRegularArgument hG n βd t (5 * (ν₃ + τ₀)) (γ₀ + 5125 * N * ν₃)
      ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y)) (B.movedPairOn hG y (secondFieldRegion ℓ 𝔟 Y))
      (SupportField.restrict (secondFieldRegion ℓ 𝔟 Y) (V.extend 1)) (movedForm (C.spacing 0) y B.form)
      (F₀ + .ofMove (C.spacing 0 : ℂ) hG (V.extend 1).toConfig B.config y) :=
    hB.isRegularArgument_movedPairOn hGc hRM hE.t_nonneg hV hβ₀ hE.βd_lt_one.le hsmall hντ
      (fun x hx x' hd ↦ h𝒳.mem_firstSetting_Y_of_mem_secondFieldRegion hL 𝔟 hx hd) hyc hy
      (fun x hx ↦ hh x (h𝒳.mem_firstSetting_Y_of_mem_secondFieldRegion hL 𝔟 hx (by simp [d1_self])))
      hF₀ hs₀ _
  have harg' : ((h𝒳.chainNewSeq hL).reblock 𝔟.eMc 𝔟.eMc_le_eM).IsRegularArgument hG n βd t (5 * (ν₃ + τ₀))
      (γ₀ + 5125 * N * ν₃) ((C.pi n ℓ.ord_le).unionSites (Cubes.shrink 1 Y))
      (B.movedPairOn hG y (secondFieldRegion ℓ 𝔟 Y))
      (SupportField.restrict (secondFieldRegion ℓ 𝔟 Y) (V.extend 1)) (movedForm (C.spacing 0) y B.form)
      (F₀ + .ofMove (C.spacing 0 : ℂ) hG (V.extend 1).toConfig B.config y) :=
    ⟨harg.regular, harg.eq, harg.form_mem, harg.form_le, harg.grad_le, harg.J_mem, harg.forms, harg.size⟩
  have hW₀ : IsWalkSupport outerSeq[h𝒳, hL, 𝔟].toSeqDom n eW E.RW E.ΩD
      {x | x.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm ∈ siteNbhd ℓ.support (C.L ^ 𝔟.eMc)} := by
    rw [hΩD]
    exact ℓ.isWalkSupport_siteNbhd_support outerSeq[h𝒳, hL, 𝔟]
      (h𝒳.chainOuterSeq_Ω_one_subset hL 𝔟.M₁_le 𝔟.eMc_add_two_le) inter_subset_right hroom
  have hdef := hK.isCubeFieldDefined_frameOver_of_subset
    (D := (h𝒳.chainNewSeq hL).reblock 𝔟.eMc 𝔟.eMc_le_eM) (D' := outerSeq[h𝒳, hL, 𝔟])
    (hn := ℓ.ord_le) 𝔟.eMc_le_eM (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL))
    (fun i ↦ h𝒳.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔟.M₁_le 𝔟.eMc_add_two_le i) hE hs hA₀
    (W := secondFieldRegion ℓ 𝔟 Y) (W₀ := siteNbhd ℓ.support (C.L ^ 𝔟.eMc)) hW₀ subset_rfl harg'
    (V := expMul (C.spacing 0 : ℂ) y B.config) (fun b hb ↦
      (PairOn.toConfig_of_mem (B.movedPairOn hG y (secondFieldRegion ℓ 𝔟 Y)) hb).symm)
  exact hdef.isCubeFieldDefined_update_gauge k

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
