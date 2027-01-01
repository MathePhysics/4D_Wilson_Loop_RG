module

public import CoreLean.WilsonLoop.Core.ExplicitPairRep
public import CoreLean.WilsonLoop.Core.FirstPairFrame
public import CoreLean.WilsonLoop.Core.LayerZeroForms
public import CoreLean.WilsonLoop.Core.OperationPairForms
public import CoreLean.WilsonLoop.Core.PairSpaceInterior
public import CoreLean.WilsonLoop.GaugeGroup.ExpAnalytic

/-!
# The current of the base at the argument of an operation

Core, `def:evaluation-pairs`(E4), `lem:first-frame-admissible`(i), (iii): the current of the base `W₀` of a pair of an argument has forms in the domain of the pair, by the requirement on the root. The second field reads this current within `M_c a₀` of the support of the label. Outside of the support the sites have the layer
zero, in which the bound of the current of a base is enough.

## Main statements

* `OperationSetting.IsMember.exists_baseCurrentForms`: **the forms of the current of the base** on the sites at which the second field reads its pair.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.OperationSetting.IsMember

open Blocks Transports Lattices SeqDom SequenceAverages PairConcrete RetainedSmallField LatticeKappa SequenceOperators Label.AreSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}
  {S : OperationSetting G K T f c ϖ a C n} {Cb : ℝ} {𝒟 : Set S.t.1.label.ChainDomains} {Yp : Finset (C.pi n S.t.1.label.ord_le).Idx} {fc : Finset (C.pi n S.t.1.label.ord_le).Idx → Label.ComponentFields C n (S.op n).toOperationParams G}
  {p : PairData S.Φ.D₀.toSeqDom N} {Fp : BaseForms N S.Φ.D₀.toSeqDom} {q : PairSize}

/-- **The forms of the current of the base on a set of the first link** (Core, `lem:first-frame-admissible`(i), (iii)) at a pair of an argument: if `W₀` is a base for the first link with the constant `τ₀`, then `J(W₀) = D^*_UK₀ + D_Uψ₀ + p₀` on every set `Y₀` of sites of `Y₃ ∩ (W' ∪ 𝒵)`, with numbers of at most `10ρ_{0,n} + τ₀` in the units of the new sequence. -/
theorem exists_baseCurrentForms_of_subset [ConnectedSpace G.carrier] (hA : S.IsMember q Cb 𝒟 Yp fc p Fp) (hmono₀ : ∀ i ≤ n, S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.ρ₀ n) {D : S.t.1.label.ChainDomains} (hYp : (C.pi n S.t.1.label.ord_le).enlargeSites 1 ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) ⊆ (C.pi n S.t.1.label.ord_le).unionSites Yp)
    {W₀ : Config N C.size} {form₀ : Form1 N C.size} (h₀ : form₀ = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom p.X) Fp.base)) (hW : W₀ = expMul (C.spacing 0 : ℂ) form₀ (S.A.centre.chainOf S.ξ.treated fc).base.toConfig) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (hB : IsBaseRep (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)) B.hG K.ν.βd τ₀ ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig form₀ W₀)
    {Y₀ : Finset (Site C.size)} (hY₀ : Y₀ ⊆ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).Y) :
    ∃ F₀ : SecondEntryForms N C.size,
      F₀.IsFormOf G (C.spacing 0 : ℂ) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig Y₀ (fun b ↦ current (C.spacing 0 : ℂ) B.hG W₀ b.1.1 b.1.2) ∧
      F₀.IsOfUnitSizeOn (S.A.h𝒳.chainNewSeq S.A.hL) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig Y₀ K.ν.βd (10 * S.Φ.ρ.ρ₀ n + τ₀) := by
  classical
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  obtain ⟨P, hP⟩ : ∃ P, P = p := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = Fp := ⟨_, rfl⟩
  have hPj := hA.order
  have hXP := hA.set
  have hΩP := hA.domains
  have hUP := hA.gauge
  have hgau := hA.gauges
  have hcurr := hA.baseCurrent
  have hf₁ := (hA.forms rfl h₀ rfl).1
  rw [← hP] at hPj hXP hΩP hUP h₀ hgau
  rw [← hP, ← hF] at hcurr
  rw [← hF] at h₀
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : GField G C.size, U₀ = (S.A.centre.chainOf S.ξ.treated fc).base := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Finset (Site C.size), T₀ = (C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated) := ⟨_, rfl⟩
  rw [← hT₀] at hXP
  rw [← hU₀] at hW hB hUP ⊢
  -- the configuration of the base on the lattice of the pairs
  obtain ⟨W₁, hW₁⟩ : ∃ W₁ : Config N (SequenceAverages.N0 S.Φ.D₀.toSeqDom), W₁ = P.baseConfig F.base := ⟨_, rfl⟩
  rw [← hW₁] at hcurr
  have hN : 4 * S.Φ.D₀.toSeqDom.L ^ P.j < SequenceAverages.N0 S.Φ.D₀.toSeqDom := by
    rw [hPj]
    exact S.Φ.D₀.size_eq_N0 ▸ C.four_mul_pow_lt_size hn
  have hgf : 0 ≤ S.Φ.ρ.gaugeFactor q := by
    cases q with
    | strict => exact (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hv.half_le
    | large => exact zero_le_one
  have hbd : (LayerBounds.explicit S.Φ.ρ.ρ₀ S.Φ.ρ.ρ₁ S.Φ.ρ.CJ (S.Φ.ρ.factor q P.j) (S.Φ.ρ.gaugeFactor q)).NonnegUpTo P.j := fun i hi ↦
    ⟨hv.factor_mul_nonneg q hi (hv.ρ₀_nonneg i), div_nonneg (hv.factor_mul_nonneg q hi (hv.ρ₀_nonneg i)) (zero_le_one.trans hv.one_le_CJ),
      mul_nonneg hgf (hv.ρ₀_nonneg i), hv.factor_mul_nonneg q hi (hv.ρ₁_nonneg i)⟩
  -- the pair of the gauge field and the current of the base
  obtain ⟨K₀, ψ₀, p₀, hE⟩ := hcurr
  obtain ⟨P', hP'⟩ : ∃ P' : PairData S.Φ.D₀.toSeqDom N, P' = ⟨P.j, P.Ω, P.X, P.U, current (aC S.Φ.D₀.toSeqDom) B.hG W₁, P.U⟩ := ⟨_, rfl⟩
  have hrep := ExplicitConditions.isLayerPairRep_onBonds (p := P') (F := ⟨0, K₀, ψ₀, p₀, 0⟩) S.Φ.D₀ B.hG G.carrier_le_complexified (by rw [hP']; exact hE) (by rw [hP']; exact hgau) (by rw [hP']; exact hbd) (by rw [hP']; exact hN) (Ω := (S.A.h𝒳.chainNewSeq S.A.hL).Ω) (Y := T₀) (U := U₀)
    (by rw [hP']; exact funext hΩP) (by rw [hP']; exact hXP) (by rw [hP']; exact hUP)
  have hPj' : P'.j = n := by rw [hP']; exact hPj
  rw [hPj'] at hrep
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : SecondEntryForms N C.size, F₁ = BaseForms.secondForms S.Φ.D₀ ⟨0, K₀, ψ₀, p₀, 0⟩ := ⟨_, rfl⟩
  rw [← hF₁] at hrep
  -- the current of the root is the current of the base
  have hWT : EqOnBondsIn T₀ (W₁.cast S.Φ.D₀.size_eq_N0.symm) W₀ := fun b hb ↦ by
    have hb' : b.2.cast S.Φ.D₀.size_eq_N0 ∈ bondsOf (fineSet S.Φ.D₀.toSeqDom P.X) b.1 := by
      rw [hXP]
      exact (cast_mem_bondsOf_fineSet_iff (S.Φ.D₀.ef_preimage_toTorus T₀)).2 hb
    have h₁ : W₁ b.1 (b.2.cast S.Φ.D₀.size_eq_N0) = expMul (aC S.Φ.D₀.toSeqDom) F.base P.U b.1 (b.2.cast S.Φ.D₀.size_eq_N0) := by
      have k : Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom P.X) F.base b.1 (b.2.cast S.Φ.D₀.size_eq_N0) = F.base b.1 (b.2.cast S.Φ.D₀.size_eq_N0) := Form1.restrictOn_apply_of_mem F.base hb'
      rw [hW₁, PairData.baseConfig, expMul, expMul, k]
    have h₂ : form₀ b.1 b.2 = F.base b.1 (b.2.cast S.Φ.D₀.size_eq_N0) := by
      rw [h₀, Form1.cast_apply_eq]
      exact Form1.restrictOn_apply_of_mem _ hb'
    rw [Config.cast_apply_eq, h₁, hW, expMul, expMul, h₂, hUP, Config.cast_apply_cast, show aC S.Φ.D₀.toSeqDom = (C.spacing 0 : ℂ) from congrArg _ S.Φ.D₀.a0_toSeqDom]
  have hJT : ∀ b ∈ innerBondsIn T₀, (PairData.onBonds S.Φ.D₀ P' T₀).toForm b.1 b.2 = current (C.spacing 0 : ℂ) B.hG W₀ b.1 b.2 := fun b hb ↦ by
    have h₁ := current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) B.hG hWT hb
    rw [PairData.toForm_onBonds S.Φ.D₀ P' hb, ← h₁, hP', ← CoreLean.current_cast S.Φ.D₀.size_eq_N0 (C.spacing 0 : ℂ) B.hG (W₁.cast S.Φ.D₀.size_eq_N0.symm) b.1 b.2, Config.cast_cast, Config.cast_rfl]
    rw [show aC S.Φ.D₀.toSeqDom = (C.spacing 0 : ℂ) from congrArg _ S.Φ.D₀.a0_toSeqDom]
  have hUT : EqOnBondsIn T₀ ((SupportField.restrict T₀ U₀).extend 1).toConfig U₀.toConfig := SupportField.eqOnBondsIn_toConfig_extend_restrict T₀ U₀ 1
  have hform₁ : F₁.IsFormOf G (C.spacing 0 : ℂ) U₀.toConfig T₀ (fun b ↦ current (C.spacing 0 : ℂ) B.hG W₀ b.1.1 b.1.2) := by
    refine SecondEntryForms.IsFormOf.congr_interior (fun b hb ↦ ?_) (SecondEntryForms.IsFormOf.congr hUT hrep.forms)
    rw [← hJT b.1 hb]
    exact ((PairData.onBonds S.Φ.D₀ P' T₀).toForm_of_mem b.2).symm
  have hsz₁ : F₁.IsOfUnitSizeOn (S.A.h𝒳.chainNewSeq S.A.hL) U₀.toConfig T₀ K.ν.βd (S.Φ.ρ.ρ₀ n) := by
    have hβ : 0 ≤ K.ν.βd := by rw [K.hν.2.2.2.2]; exact B.hβd.1.le
    refine SecondEntryForms.IsOfUnitSizeOn.congr (U := ((SupportField.restrict T₀ U₀).extend 1).toConfig) ((SecondEntryForms.isOfUnitSizeOn_iff_forall_layerOf (n := n) hβ ?_).2 fun m hm ↦ ?_) hUT
    · rw [Label.AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := S.A.h𝒳) (hL := S.A.hL)]
      exact disjoint_empty_right _
    · have h₁ := hrep.size m hm
      rw [← S.hβd] at h₁
      refine h₁.mono_const ?_
      have h₂ : 0 ≤ S.Φ.ρ.factor q P.j m * S.Φ.ρ.ρ₀ m := hv.factor_mul_nonneg q (hPj.symm ▸ hm) (hv.ρ₀_nonneg m)
      have h₃ : S.Φ.ρ.factor q P.j m * S.Φ.ρ.ρ₀ m ≤ S.Φ.ρ.ρ₀ m := mul_le_of_le_one_left (hv.ρ₀_nonneg m) (hv.factor_mem q (hPj.symm ▸ hm)).2
      exact (div_le_self h₂ hv.one_le_CJ).trans (h₃.trans (hmono₀ m hm))
  -- the sites of the region
  have hYY : ∀ x ∈ Y₀, x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).Y := fun _ hx ↦ hY₀ hx
  have hT : ∀ x ∈ Y₀, (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x ≠ 0 → ∀ w, dinf w x ≤ C.L ^ (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x + 4 → w ∈ T₀ := fun x hx hx₀ w hw ↦ by
    have hsc : (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x ≤ n := (S.A.h𝒳.chainNewSeq S.A.hL).sc_le_of_notMem (by simp [Label.AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := S.A.h𝒳) (hL := S.A.hL)])
    have hp : 0 < C.L ^ (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x := Nat.pow_pos C.L_pos
    have hp' : C.L ^ (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hsc
    have hp₀ : 0 < C.L ^ n := Nat.pow_pos C.L_pos
    have hM : 28 * C.L ^ n ≤ C.M * C.L ^ n := Nat.mul_le_mul_right _ (S.A.hL.trans C.L_le_M)
    rw [hT₀]
    refine mem_inter.2 ⟨hYp ((C.pi n S.t.1.label.ord_le).siteNbhd_subset_enlargeSites 1 _ (mem_siteNbhd.2 ⟨x, (mem_inter.1 (hYY x hx)).1, ?_⟩)), ?_⟩
    · rw [mul_one, C.pi_side]
      omega
    · refine Label.AreSmallOld.mem_support_union_of_mem_chainNewSeq S.A.h𝒳 S.A.hL (e' := 1) (by have := S.A.𝔫.toBoundaryParams.eMc_add_two_le; omega) (Nat.one_le_iff_ne_zero.2 hx₀) (hsc.trans hn) (x := x) ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.mem_sc x) ?_
      have h₁ : 28 * C.L ^ (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x ≤ C.L * C.L ^ (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x := Nat.mul_le_mul_right _ S.A.hL
      rw [pow_one]
      omega
  have hWm : ∀ μ x, W₀ μ x ∈ G.complexified := fun μ x ↦ by
    rw [hW, expMul]
    refine G.complexified.mul_mem ?_ (G.carrier_le_complexified (U₀ μ x).2)
    rw [mul_smul]
    exact GaugeGroup.expU_I_smul_mem_complexified ((G.lieCSubmodule B.hG).smul_mem (C.spacing 0 : ℂ) (hf₁ μ x).1)
  have hcur : ∀ b ∈ innerBondsIn Y₀, C.spacing 0 ^ 3 * ‖current (C.spacing 0 : ℂ) B.hG W₀ b.1 b.2‖ ≤ τ₀ := fun b hb ↦ by
    have hx : b.2 ∈ Y₀ := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn Y₀ hb)).1
    have h₁ := hB.current_le b.2 (hYY b.2 hx)
    have h₂ : ‖current (C.spacing 0 : ℂ) B.hG W₀ b.1 b.2‖ ≤ ‖fun μ ↦ current (C.spacing 0 : ℂ) B.hG W₀ μ b.2‖ := norm_le_pi_norm (fun μ ↦ current (C.spacing 0 : ℂ) B.hG W₀ μ b.2) b.1
    exact (mul_le_mul (pow_le_pow_left₀ (C.toScales.spacing_pos 0).le (C.toScales.spacing_monotone (Nat.zero_le _)) 3) h₂ (norm_nonneg _) (pow_nonneg (C.toScales.spacing_pos _).le 3)).trans h₁
  exact SecondEntryForms.exists_isFormOf_of_layerZero (S := C.toScales) (D := S.A.h𝒳.chainNewSeq S.A.hL) (G := G) B.hG (U := U₀.toConfig) (fun μ x ↦ (U₀ μ x).2) (F := F₁) (T := T₀) (Y := Y₀) (J := current (C.spacing 0 : ℂ) B.hG W₀) (β := K.ν.βd) (γ := S.Φ.ρ.ρ₀ n) (γ' := τ₀)
    (hv.ρ₀_nonneg n) hτ₀ hform₁ hsz₁ (fun b _ ↦ current_mem_lieC (C.spacing 0 : ℂ) B.hG hWm b.1 b.2) hT (fun b hb _ ↦ hcur b hb)

/-- **The forms of the current of the base** (Core, `lem:first-frame-admissible`(i), (iii)) at a pair of an argument: if `W₀` is a base for the first link with the constant `τ₀`, then `J(W₀) = D^*_UK₀ + D_Uψ₀ + p₀` on the sites at which the second field reads its pair, with numbers of at most `10ρ_{0,n} + τ₀` in the units of the new sequence. -/
theorem exists_baseCurrentForms [ConnectedSpace G.carrier] (hA : S.IsMember q Cb 𝒟 Yp fc p Fp) (hmono₀ : ∀ i ≤ n, S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.ρ₀ n) {D : S.t.1.label.ChainDomains} (hYp : (C.pi n S.t.1.label.ord_le).enlargeSites 1 ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) ⊆ (C.pi n S.t.1.label.ord_le).unionSites Yp)
    {W₀ : Config N C.size} {form₀ : Form1 N C.size} (h₀ : form₀ = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom p.X) Fp.base)) (hW : W₀ = expMul (C.spacing 0 : ℂ) form₀ (S.A.centre.chainOf S.ξ.treated fc).base.toConfig) {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀)
    (hB : IsBaseRep (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)) B.hG K.ν.βd τ₀ ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig form₀ W₀) :
    ∃ F₀ : SecondEntryForms N C.size,
      F₀.IsFormOf G (C.spacing 0 : ℂ) ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig (secondFieldRegion S.t.1.label S.A.𝔫.toBoundaryParams D.Y₃) (fun b ↦ current (C.spacing 0 : ℂ) B.hG W₀ b.1.1 b.1.2) ∧
      F₀.IsOfUnitSizeOn (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).D ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig (secondFieldRegion S.t.1.label S.A.𝔫.toBoundaryParams D.Y₃) K.ν.βd (10 * S.Φ.ρ.ρ₀ n + τ₀) := by
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀ : Finset (Site C.size), Y₀ = secondFieldRegion S.t.1.label S.A.𝔫.toBoundaryParams D.Y₃ := ⟨_, rfl⟩
  have hYY : Y₀ ⊆ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).Y := fun x hx ↦
    Label.AreSmallOld.mem_firstSetting_Y_of_mem_secondFieldRegion S.A.h𝒳 S.A.hL S.A.𝔫.toBoundaryParams (x := x) (hY₀ ▸ hx) (by rw [d1_self]; exact Nat.zero_le _)
  have hYX : Y₀ ⊆ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X := hYY.trans (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).Y_subset_X
  obtain ⟨F₀, hF₀, hs₀⟩ : ∃ F₀ : SecondEntryForms N C.size,
      F₀.IsFormOf G (C.spacing 0 : ℂ) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig Y₀ (fun b ↦ current (C.spacing 0 : ℂ) B.hG W₀ b.1.1 b.1.2) ∧
      F₀.IsOfUnitSizeOn (S.A.h𝒳.chainNewSeq S.A.hL) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig Y₀ K.ν.βd (10 * S.Φ.ρ.ρ₀ n + τ₀) :=
    hA.exists_baseCurrentForms_of_subset hmono₀ (D := D) hYp (W₀ := W₀) (form₀ := form₀) h₀ hW (τ₀ := τ₀) hτ₀ hB (Y₀ := Y₀) hYY
  have hUX : EqOnBondsIn Y₀ (S.A.centre.chainOf S.ξ.treated fc).base.toConfig ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig := fun b hb ↦
    (SupportField.eqOnBondsIn_toConfig_extend_restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base 1 b (bondsIn_mono hYX hb)).symm
  rw [← hY₀]
  exact ⟨F₀, SecondEntryForms.IsFormOf.congr hUX hF₀, SecondEntryForms.IsOfUnitSizeOn.congr hs₀ hUX⟩

end CoreLean.WilsonLoop.OperationSetting.IsMember

end
