module

public import CoreLean.WilsonLoop.Core.DensityRTermsDomain
public import CoreLean.WilsonLoop.Core.OldTermFunctions
public import CoreLean.WilsonLoop.Core.OldTermsLink
public import CoreLean.WilsonLoop.Core.PairSpaceEquality
public import CoreLean.WilsonLoop.Core.PlaquetteBound
public import CoreLean.WilsonLoop.Core.SelfRepresentative
public import CoreLean.RetainedLandauBox

/-!
# The pair of a regular gauge field lies in the space of its scale

Core (`BALABAN_CORE.tex`), `lem:regular-membership` with `def:pair-space`: a field with values in `G` whose plaquettes and whose current are small in the unit `a_j` on a neighbourhood
of a set `X` gives, with its current, a pair of the space `𝔘^c_j(X; α₀, α₁)`.  The field need not be critical, and the bounds are asked within one cube `Ma_j` of `X` only.  In the proof of
`prop:lumped-real`, "The terms attached to `Z`", the regular terms are read at the first configuration `c₁` of the body of a component, which is regular with a constant multiple of `a_⋆`.
-/

@[expose] public section

open Finset Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField LatticePaths BlockHolonomies Blocks _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}

/-- **A field which is regular near `X` is regular on a margin of `X`** (`HasMargin`), for the torus sequence. -/
theorem hasMargin_of_near [CompactSpace G.carrier] {R e : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R) (hG : G.LieInput) {j : ℕ} {X W : Finset (Site C.size)}
    (hW : ∀ x ∈ X, ∀ y, dinf x y ≤ C.M * C.L ^ j → y ∈ W) {t : ℝ} (ht : 0 ≤ t) {U : GField G C.size}
    (hplaq : ∀ p ∈ plaquettesIn W, (plaqDev U p : ℝ) ≤ t * (C.spacing 0 / C.spacing j) ^ 2)
    (hcur : ∀ b ∈ innerBondsIn W, ‖current (C.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ ≤ t / C.spacing j ^ 3)
    (he : e + 1 ≤ C.M) : HasMargin hG D.toSeqDom j (C.toTorus X) ((e : ℕ) * sp D.toSeqDom.L D.toSeqDom.k j) t (U.toConfig.cast D.size_eq_N0) := by
  have hsub : ∀ x : Site C.size, x.cast D.size_eq_N0 ∈ RetainedSmallField.fineSet D.toSeqDom (extSet D.toSeqDom (C.toTorus X) ((e : ℕ) * sp D.toSeqDom.L D.toSeqDom.k j)) → x ∈ W := by
    rintro x ⟨p, hp, hd⟩
    have hs := Lattices.sp_pos (k := D.toSeqDom.k) D.toSeqDom.Lpos j
    have ha := SequenceAverages.a0_pos D.toSeqDom
    obtain ⟨x₀, hx₀, hpx⟩ := Scales.mem_toTorus.1 hp
    have hsp : sp C.L C.k 0 = SequenceAverages.a0 D.toSeqDom := by
      change (C.L : ℝ) ^ 0 * _ = _
      rw [pow_zero, one_mul]
      rfl
    have h1 : dist p (D.toSeqDom.ef (x₀.cast D.size_eq_N0)) ≤ SequenceAverages.a0 D.toSeqDom / 2 := by
      rw [D.ef_cast_eq_emb x₀]
      exact (Metric.mem_closedBall.1 hpx).trans_eq (congrArg (· / 2) hsp)
    have h2 : dist (D.toSeqDom.ef (x₀.cast D.size_eq_N0)) (D.toSeqDom.ef (x.cast D.size_eq_N0)) ≤ ((e * C.L ^ j + 1 : ℕ) : ℝ) * SequenceAverages.a0 D.toSeqDom := by
      have h3 := dist_triangle_right (D.toSeqDom.ef (x₀.cast D.size_eq_N0)) (D.toSeqDom.ef (x.cast D.size_eq_N0)) p
      rw [dist_comm _ p] at h3
      have h4 : ((e : ℕ) : ℝ) * sp D.toSeqDom.L D.toSeqDom.k j = ((e * C.L ^ j : ℕ) : ℝ) * SequenceAverages.a0 D.toSeqDom := by
        change (e : ℝ) * ((C.L : ℝ) ^ j * eta C.L C.k) = ((e * C.L ^ j : ℕ) : ℝ) * eta C.L C.k
        push_cast
        ring
      rw [h4] at hd
      push_cast at hd ⊢
      linarith only [h1, h3, hd, ha]
    rw [WalkFamilies.dist_ef_eq, dinf_cast] at h2
    have h5 : dinf x₀ x ≤ e * C.L ^ j + 1 := by exact_mod_cast le_of_mul_le_mul_right h2 ha
    have h6 : 1 ≤ C.L ^ j := Nat.one_le_pow _ _ C.L_pos
    refine hW x₀ hx₀ x (h5.trans ((Nat.add_le_add_left h6 _).trans ?_))
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ he
  have hcorner : ∀ {μ ν : Fin 4} {x : Site C.size}, PlaqIn (RetainedSmallField.fineSet D.toSeqDom (extSet D.toSeqDom (C.toTorus X) ((e : ℕ) * sp D.toSeqDom.L D.toSeqDom.k j))) μ ν (x.cast D.size_eq_N0) →
      PlaqIn (W : Set (Site C.size)) μ ν x := fun {μ ν x} h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [← Site.cast_unit D.size_eq_N0, ← Site.cast_add] at h2
    rw [← Site.cast_unit D.size_eq_N0, ← Site.cast_add] at h3
    rw [← Site.cast_unit D.size_eq_N0, ← Site.cast_unit D.size_eq_N0, ← Site.cast_add, ← Site.cast_add] at h4
    exact ⟨hsub _ h1, hsub _ h2, hsub _ h3, hsub _ h4⟩
  have hc : 0 ≤ t * (C.spacing 0 / C.spacing j) ^ 2 := by positivity
  refine ⟨_, fun _ _ _ => rfl, fun μ x _ => (LatticeKappa.isGField_cast _).2 U.isGField_toConfig μ x, fun μ ν x hx => ?_, fun μ x hx h6 => ?_⟩
  · obtain ⟨y, rfl⟩ : ∃ y : Site C.size, y.cast D.size_eq_N0 = x := ⟨x.cast D.size_eq_N0.symm, Site.cast_cast_symm _ x⟩
    rw [plaq_cast, D.a0_toSeqDom, D.sp_toSeqDom]
    exact (plaqBoundHS_toConfig_iff hc).2 hplaq μ ν y (hcorner hx)
  · obtain ⟨y, rfl⟩ : ∃ y : Site C.size, y.cast D.size_eq_N0 = x := ⟨x.cast D.size_eq_N0.symm, Site.cast_cast_symm _ x⟩
    rw [D.a0_toSeqDom, current_cast, D.sp_toSeqDom]
    refine hcur (μ, y) (mem_innerBondsIn.2 fun ν hν => ⟨plaqIn_coe_iff.1 (hcorner (h6 ν hν).1), plaqIn_coe_iff.1 (hcorner ?_)⟩)
    rw [Site.cast_sub, Site.cast_unit]
    exact (h6 ν hν).2

/-- **The pair of a regular gauge field and its current lies in the space of its scale** (Core `lem:regular-membership`, `def:pair-space`): for a block size beyond a threshold and any radii
`α₀`, `α₁` there is `τ > 0` such that this holds if the plaquettes and the current are at most `τ` in the unit `a_j` within `Ma_j` of `X`. -/
theorem exists_ofCurrent_mem_pairSpace [CompactSpace G.carrier] [ConnectedSpace G.carrier] {L : ℕ} (hL : 28 ≤ L) {h : ℕ} (hLh : L = 2 * h + 1) (hh : 1 ≤ h) :
    ∃ m₀ : ℕ, ∀ {P₀ : DerivedConstants G.lieInput_of_compactSpace L}, P₀.Good → PairGridGood G G.lieInput_of_compactSpace G.isClosed_mats G.isConnected_carrier h hh P₀ →
      ∀ eM, m₀ ≤ eM → ∀ (Br : ℝ) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → ∃ τ : ℝ, 0 < τ ∧ ∀ C : CubeSystem, C.L = L → C.eM = eM → ∀ Pp : PairSpaceParams N C G,
      Pp.setting.consts.SameNumbers P₀ → Pp.Br = Br → ∀ {j : ℕ}, j ≤ C.k → ∀ {X W : Finset (Site C.size)}, (∀ x ∈ X, ∀ y, dinf x y ≤ C.M * C.L ^ j → y ∈ W) →
      ∀ {U : GField G C.size}, (∀ p ∈ plaquettesIn W, (plaqDev U p : ℝ) ≤ τ * (C.spacing 0 / C.spacing j) ^ 2) →
      (∀ b ∈ innerBondsIn W, ‖current (C.spacing 0 : ℂ) Pp.setting.hG U.toConfig b.1 b.2‖ ≤ τ / C.spacing j ^ 3) →
      PairOn.ofCurrent (C.spacing 0 : ℂ) Pp.setting.hG X U.toConfig ∈ pairSpace Pp j X α₀ α₁ α₀ := by
  by_cases hR : ∃ R : SeqDom, R.L = L
  case neg => exact ⟨0, fun _ _ _ _ _ _ _ _ _ => ⟨1, one_pos, fun C e => (hR ⟨C.seqDom, e⟩).elim⟩⟩
  obtain ⟨R₀, rfl⟩ := hR
  have hG := G.lieInput_of_compactSpace
  obtain ⟨m₁, hBox⟩ := RetainedGauge.retained_landau_box R₀ G hG G.isClosed_mats G.isConnected_carrier
  have hSize : 2 ≤ 21 * R₀.L * R₀.L ^ m₁ := by
    have h1 : 1 ≤ R₀.L ^ m₁ := Nat.one_le_pow _ _ (by omega)
    exact le_trans (by omega : 2 ≤ 21 * R₀.L * 1) (Nat.mul_le_mul_left _ h1)
  refine ⟨m₁ + 3, fun {P₀} hP₀ hpg eM heM Br α₀ α₁ hα₀ hα₁ => ?_⟩
  obtain ⟨c₅, cdl, Crm, c₁, hc₅, hcdl, hCrm, hc₁, hrep⟩ := exists_currentPair_rep G hG G.isClosed_mats G.isConnected_carrier G.carrier_le_complexified R₀ hL P₀ hP₀ hSize hBox
  obtain ⟨c₂, hc₂, hup⟩ := exists_mem_pairSpace_of_upstream G hG G.isClosed_mats G.isConnected_carrier R₀ P₀ hP₀ hLh hh hpg
  obtain ⟨rG, hrG⟩ := GaugeGroup.exists_isLogRadius G
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast (by omega : 0 < R₀.L)
  have hlin : ∀ (K d : ℝ), 0 < d → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), K * ρ ≤ d := fun K d hd =>
    (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually (Iic_mem_nhds hd)
  -- the radii
  have hexp : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), Real.exp (20 * R₀.L * (R₀.L : ℝ) ^ eM * Br * ρ) - 1 ≤ rG :=
    ((((by fun_prop : Continuous fun ρ : ℝ => Real.exp (20 * R₀.L * (R₀.L : ℝ) ^ eM * Br * ρ) - 1)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually (Iic_mem_nhds hrG.pos)
  obtain ⟨a, ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩, ha0⟩ := (((hlin 1 α₀ hα₀).and (hlin 1 α₁ hα₁)).and (((hlin ((R₀.L : ℝ) ^ 2) (min c₁ c₂) (lt_min hc₁ hc₂)).and (hlin (R₀.L : ℝ) (min c₁ c₂) (lt_min hc₁ hc₂))).and hexp)
    |>.and self_mem_nhdsWithin).exists
  replace ha0 : 0 < a := ha0
  rw [one_mul] at a1 a2
  -- the bound of the field
  obtain ⟨τ, ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6⟩, hτ⟩ := (((hlin (20 * (R₀.L : ℝ) ^ 4 * (R₀.L : ℝ) ^ eM) c₅ hc₅).and (hlin ((R₀.L : ℝ) ^ eM * 2) cdl hcdl)).and
    (((hlin (Real.sqrt N) (1 / 512) (by norm_num)).and (hlin 1 (1 / 512) (by norm_num))).and ((hlin (Crm * 2) a ha0).and (hlin 1 a ha0))) |>.and self_mem_nhdsWithin).exists
  replace hτ : 0 < τ := hτ
  rw [one_mul] at b4 b6
  refine ⟨τ, hτ, ?_⟩
  intro C hCL hCe Pp hP hBr j hj X W hW U hplaq hcur
  obtain ⟨D, hD⟩ : ∃ D, D = DomainSeq.torus C.toScales C.eM C.eM_le_mT 1 0 (Nat.zero_le _) := ⟨_, rfl⟩
  have hLr : (C.L : ℝ) = R₀.L := by rw [hCL]
  have hme := Pp.setting.pair.mc_add_two_le
  have hMc : 2 * (27 + C.L) * C.L ^ Pp.setting.pair.mc ≤ C.L ^ C.eM := by
    refine le_trans ?_ (Nat.pow_le_pow_right C.L_pos hme)
    rw [pow_add, mul_comm (C.L ^ _)]
    refine Nat.mul_le_mul_right _ ?_
    rw [pow_two]
    have h1 : 28 * C.L ≤ C.L * C.L := Nat.mul_le_mul_right _ (by omega)
    omega
  have hbox : C.L * (21 * R₀.L * C.L ^ m₁) ≤ C.L ^ C.eM := by
    refine le_trans ?_ (Nat.pow_le_pow_right C.L_pos (heM.trans_eq hCe.symm))
    rw [← hCL, pow_add]
    calc C.L * (21 * C.L * C.L ^ m₁) = C.L ^ m₁ * (21 * (C.L * C.L)) := by ring
      _ ≤ C.L ^ m₁ * (C.L * (C.L * C.L)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  have hmar := hasMargin_of_near D Pp.setting.hG hW hτ.le hplaq hcur (e := 21 * R₀.L * C.L ^ m₁) (by
    have h1 : 2 * (21 * R₀.L * C.L ^ m₁) ≤ C.L * (21 * R₀.L * C.L ^ m₁) := Nat.mul_le_mul_right _ (by omega)
    have h2 : 1 ≤ C.L ^ m₁ := Nat.one_le_pow _ _ C.L_pos
    have h3 : 21 * R₀.L * 1 ≤ 21 * R₀.L * C.L ^ m₁ := Nat.mul_le_mul_left _ h2
    have h4 : C.M = C.L ^ C.eM := rfl
    omega)
  have hrepU := hrep D.toSeqDom (Pp.setting.pair.transport D.toSeqDom rfl rfl Pp.setting.pair.mc_le) hCL hP Pp.setting.layer_ϱb.ge hMc
    (show m₁ ≤ C.eM by omega) hbox (j := j) hj hτ (α₀ := a) (α₁ := a) (by change 20 * (C.L : ℝ) ^ 4 * (C.L : ℝ) ^ C.eM * τ ≤ c₅; rw [hLr, hCe]; exact b1)
    (by change (C.L : ℝ) ^ C.eM * (τ + τ) ≤ cdl; rw [hLr, hCe, ← two_mul, ← mul_assoc]; exact b2) b3 b4 (by rw [← two_mul, ← mul_assoc]; exact b5) b6 b6
    (by change (C.L : ℝ) ^ 2 * a ≤ c₁; rw [hLr]; exact a3.trans (min_le_left _ _)) (by change (C.L : ℝ) * a ≤ c₁; rw [hLr]; exact a4.trans (min_le_left _ _))
    ((LatticeKappa.isGField_cast _).2 U.isGField_toConfig) hmar
  have hmem := hup Pp D hCL hP hMc (j := j) (X := X) (rG := rG) ha0.le ha0 (by rw [hLr]; exact a3.trans (min_le_right _ _)) (by rw [hLr]; exact a4.trans (min_le_right _ _)) hrG
    (by rw [CubeSystem.M, Nat.cast_pow, hLr, hCe, hBr]; exact a5) _ ⟨_, _, hrepU⟩
  rw [pairOnEquiv_symm_currentPair, show PairConcrete.aC D.toSeqDom = (C.spacing 0 : ℂ) from congrArg _ D.a0_toSeqDom] at hmem
  exact pairSpace_mono a1 a2 a1 hmem

end CoreLean.WilsonLoop

end
