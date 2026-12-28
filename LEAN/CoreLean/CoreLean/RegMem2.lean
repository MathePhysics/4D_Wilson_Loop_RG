module

public import CoreLean.DomainPair5
public import CoreLean.DomainPair6
public import CoreLean.RegMem1

@[expose] public section

/-! # `lem:regular-membership`(iv): the derived configurations from `lem:layer-pair`(i)

BALABAN_CORE.tex (`959793639893`), proof of `lem:regular-membership`, the condition (iv): "We apply Lemma
`lem:layer-pair` with `m − 1` in the place of `n`, with the sequence `{Ω_i}_{i ⩽ m}` …, with `Y ≔ Z` … the sequence
localised to `Z` … is the minimal sequence of `Z` of the order `m`, and all the points of `Z` lie in the last layer …,
whose unit is `a_m`. So the configuration `U₀` of that definition is the configuration `U_{m,Z}(U; U)` …, and
`U_{m,Z}(𝐔; U) = (𝐔^Z)^{w_B}`; by Lemma `lem:layer-pair`(i) both are defined. By `eq:layer-pair-bounds` the plaquettes
and the currents of `U₀` and of `𝐔^Z` at the plaquettes and the bonds of `Z^{∼−1}` are at most
`C_dl(α^Z₀ + α^Z₁)` times `(a₀/a_m)²` and `a_m^{−3}`. Those of `(𝐔^Z)^{w_B}` are their conjugates by `w_B` …, and
`‖w_B‖‖w_B^{−1}‖ ⩽ 9/8 · 8/7 ⩽ 2`."

Here with the minimal sequence of `Z` of the order `n + 1` as the sequence of `lem:layer-pair` localised to `Z` for
`univSeq S n` (`localisedSeq_univ`), whose units are `a_{n+1}` (`plaqUnit_univSeq`, `bondUnit_univSeq`): for a pair on
the bonds of `Z` with the hypotheses of `lem:layer-pair`, the derived configurations `U_{n+1,Z}(𝐔; U)` and
`U_{n+1,Z}(U; U)` are defined (`DerivedHypotheses`, from a chart of the localised sequence transported to `derivedSeq`)
and their plaquettes and currents on `Z^{∼−2}` are at most `2C_dl(α₀ + α₁)` times `(a₀/a_{n+1})²` and `a_{n+1}^{−3}`:
`U_{n+1,Z}(𝐔; U) = c.critical.gauge c.wB` (`derivedMinimiser_localised`, `gauge_bounds_tildeNeg_K` with `K = 2`), and
`U_{n+1,Z}(U; U)` is `U₀` of a chart at `(U, U)` (`chart_self`, `chart_critical_self`, `chart_wB_self`). The core's
region `Z^{∼−1}` is `Z^{∼−2}` here, the region of the condition (iv) of `def:pair-space`, which is what the consumers of
`lem:regular-membership` use.
* `layer_derived_bounds`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
open SupportCont (Six)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The derived configurations of `Z` from `lem:layer-pair`(i)** (see the module documentation). -/
theorem layer_derived_bounds (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ cdl Cdl : ℝ, 0 < cdl ∧ 0 < Cdl ∧
    ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      (hn : n + 1 ≤ S.k) → (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ Z : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Z →
    let SY := localisedSeq (univSeq S n hn) Q.P.m₁ Q.mc (n + 1) Z hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Zf := SeqDom.ef TY ⁻¹' Z
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdl →
    ∀ (Ufull Vfull : Config N (SequenceAverages.N0 S)) (A' : supportBondSet TY Zf → Mat),
      (∀ b, restrictSupport TY Zf Ufull b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) →
      restrictSupport TY Zf Vfull = supportMove (restrictSupport TY Zf Ufull) A' →
      (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Z ∩ (univSeq S n hn).Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Zf (restrictSupport TY Zf Ufull)) μ ν x : Mat) - 1) ≤
          α₀ * (a0 S / sp S.L S.k i) ^ 2) →
      (∀ i ≤ n + 1, ∀ b : supportBondSet TY Zf,
        b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Z ∩ (univSeq S n hn).Ω i)) → sp S.L S.k i * ‖A' b‖ ≤ α₁) →
      DerivedHypotheses S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le Z Ufull Vfull ∧
      DerivedHypotheses S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le Z Ufull Ufull ∧
      ∀ W : Config N (SequenceAverages.N0 S),
        (W = derivedMinimiser S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le Z Ufull Vfull ∨
          W = derivedMinimiser S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le Z Ufull Ufull) →
        (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Z)) μ ν x →
          hs ((plaq W μ ν x : Mat) - 1) ≤ 2 * Cdl * (α₀ + α₁) * (a0 S / sp S.L S.k (n + 1)) ^ 2) ∧
        (∀ μ x, x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Z)) μ →
          sp S.L S.k (n + 1) ^ 3 * ‖current (aC S) hG W μ x‖ ≤ 2 * Cdl * (α₀ + α₁)) := by
  classical
  obtain ⟨cdl, Cdl, hcdl, hCdl, hLP⟩ := layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨cA, KA, hcA, -, hVP⟩ := layerPair_v_pair G hG hGc hconn R₀ P₀ hP₀ (cax := 1) one_pos
  refine ⟨min cdl cA, Cdl, lt_min hcdl hcA, hCdl, ?_⟩
  intro S n Q hSL hSame hϱ hn h27 hmc hM Z hZ SY TY Zf α₀ α₁ hα₀ hα₁ hsmall Ufull Vfull A' hUG hA'l hVeq hPl hA'b
  set U := restrictSupport TY Zf Ufull with hUdef
  have hΩ2 : (univSeq S n hn).Ω (n + 2) = ∅ := ite_eq_right_of_eq_false _ _ (eq_false (by omega))
  obtain ⟨⟨hNE, hI⟩, -, -, -, -⟩ := hLP (univSeq S n hn) n (Q.toUniv n hn) hSL hSame hϱ hn hΩ2 h27 hmc hM
    Z hZ Z (layerSupport_self (univSeq S n hn) Z) α₀ α₁ hα₀ hα₁ (hsmall.trans (min_le_left _ _)) U (restrictSupport TY Zf Vfull) A' hUG hA'l hVeq hPl hA'b
  have hA0b : ∀ i ≤ n + 1, ∀ b : supportBondSet TY Zf,
      b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Z ∩ (univSeq S n hn).Ω i)) →
      sp (univSeq S n hn).L (univSeq S n hn).k i * ‖(fun _ : supportBondSet TY Zf => (0 : Mat)) b‖ ≤ α₁ :=
    fun i _ b _ => by simp only [norm_zero, mul_zero]; exact hα₁.le
  obtain ⟨⟨-, hI₀⟩, -, -, -, -⟩ := hLP (univSeq S n hn) n (Q.toUniv n hn) hSL hSame hϱ hn hΩ2 h27 hmc hM
    Z hZ Z (layerSupport_self (univSeq S n hn) Z) α₀ α₁ hα₀ hα₁ (hsmall.trans (min_le_left _ _)) U U (fun _ => 0) hUG
    (fun _ => G.lie_subset_lieC G.zero_mem_lie) (supportMove_zero U).symm hPl hA0b
  -- the charts
  obtain ⟨c, hc⟩ := derivedMinimiser_localised S Q n hn hmc h27 Z Ufull Vfull hNE
  obtain ⟨d₀, -⟩ := chart_self c
  obtain ⟨c₀, hc₀⟩ := derivedMinimiser_localised S Q n hn hmc h27 Z Ufull Ufull ⟨d₀⟩
  -- the derived hypotheses
  have hS := localisedSeq_univ S n hn Q.P.m₁ Q.mc Z hmc h27
  have hRU := restrict_heq hS (P₁ := Q.P) (P₂ := Q.P) HEq.rfl (Y₁ := Z) (Y₂ := Z) HEq.rfl (hm₁ := Q.m₁_le)
    (hm₂ := Q.m₁_le) (C₁ := Ufull) (C₂ := Ufull) HEq.rfl
  have hRV := restrict_heq hS (P₁ := Q.P) (P₂ := Q.P) HEq.rfl (Y₁ := Z) (Y₂ := Z) HEq.rfl (hm₁ := Q.m₁_le)
    (hm₂ := Q.m₁_le) (C₁ := Vfull) (C₂ := Vfull) HEq.rfl
  obtain ⟨cd, -⟩ := supportChart_transport hS HEq.rfl HEq.rfl hRU hRV c
  obtain ⟨cd₀, -⟩ := supportChart_transport hS HEq.rfl HEq.rfl hRU hRU c₀
  have hDH : DerivedHypotheses S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le Z Ufull Vfull := cd.toDerived.hypotheses
  have hDH₀ : DerivedHypotheses S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le Z Ufull Ufull := cd₀.toDerived.hypotheses
  refine ⟨hDH, hDH₀, fun W hW => ?_⟩
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hmM : 1 ≤ S.mM := by
    by_contra h0
    have h0' : S.mM = 0 := by omega
    rw [h0', pow_zero] at hM
    have := Nat.one_le_pow Q.mc S.L S.Lpos
    nlinarith only [hM, this]
  have hsub2 : ∀ x : Site (SequenceAverages.N0 S), x ∈ fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Z) →
      x ∈ SeqDom.ef TY ⁻¹' (tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Z ∩ Z) := fun x hx => by
    have hs := gridSide_pos S S.mM n
    have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
    have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
    have h1 := tilde_tildeNeg_two S hs hM0 hp Z (Or.inl hx)
    exact ⟨h1, tildeNeg_subset S hs hM0 hp Z h1⟩
  have hU1 : (univSeq S n hn).Ω 1 = univ := ite_eq_left_of_eq_true _ ∅ (eq_true (by omega : 1 ≤ n + 1))
  have hSix : ∀ (μ : Fin 4) (x : Site (SequenceAverages.N0 S)),
      x ∈ bondsOf (fineSet S (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Z)) μ → Six (PlaqIn Zf) μ x := fun μ x hx =>
    (layerSupport_self (univSeq S n hn) Z).six (S := univSeq S n hn) (Nat.le_of_lt hn) hmM (hsub2 _ hx.1).1 (hsub2 _ hx.2).1
      (hU1.symm ▸ mem_univ _) (hU1.symm ▸ mem_univ _)
  rcases hW with rfl | rfl
  · -- `U_{n+1,Z}(𝐔; U) = c.critical.gauge c.wB`
    obtain ⟨-, -, -, hw, hw8, -, -, hplaqI, hcurI⟩ := hI c
    obtain ⟨c', hc'⟩ := chart_cast_exists hVeq c
    have hwc : ∀ z, c.wB z ∈ G.complexified := fun z => by
      have h0 := ((hVP (univSeq S n hn) n (Q.toUniv n hn) hSL hSame hϱ hn h27 hmc hM Z hZ Z (layerSupport_self (univSeq S n hn) Z) α₀ α₁ hα₀ hα₁
        (hsmall.trans (min_le_right _ _)) U A' hUG hA'l hPl hA'b).1 c').2.1 z
      convert h0 using 1
      exact (congrFun hc' z).symm
    have hK : ∀ z, ‖((c.wB z : Matˣ) : Mat)‖ * ‖(((c.wB z)⁻¹ : Matˣ) : Mat)‖ ≤ 2 := fun z => by
      have hε1 : Cdl * α₁ < 1 := by linarith only [hw8]
      have h1 := RetainedSmallField.norm_inv_le_of_sub hε1 (hw z)
      have h2 := RetainedSmallField.norm_le_one_add_of_sub (hw z)
      have hε0 : 0 ≤ Cdl * α₁ := by positivity
      have h3 : (1 + Cdl * α₁) * (1 - Cdl * α₁)⁻¹ ≤ 2 := by
        rw [mul_inv_le_iff₀ (by linarith only [hw8])]; nlinarith only [hw8, hε0]
      calc ‖((c.wB z : Matˣ) : Mat)‖ * ‖(((c.wB z)⁻¹ : Matˣ) : Mat)‖ ≤ (1 + Cdl * α₁) * (1 - Cdl * α₁)⁻¹ :=
            mul_le_mul h2 h1 (norm_nonneg _) (by linarith only [hε0])
        _ ≤ 2 := h3
    obtain ⟨hDP, hDJ⟩ := gauge_bounds_tildeNeg_K hG S (n := n) (by omega) hmM Z
      (derivedMinimiser S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le Z Ufull Vfull) c.critical c.wB hwc hK
      (fun μ x _ => congrFun (congrFun hc μ) x)
    refine ⟨fun μ ν x hμν hP => ?_, fun μ x hx => ?_⟩
    · obtain ⟨-, h1⟩ := hDP μ ν x hP
      have h2 := (hplaqI μ ν x hμν ⟨hsub2 _ hP.1, hsub2 _ hP.2.1, hsub2 _ hP.2.2.1, hsub2 _ hP.2.2.2⟩).2
      have hv : plaqUnit (univSeq S n hn) μ ν x = sp S.L S.k (n + 1) := plaqUnit_univSeq S n hn μ ν x
      replace h2 : hs ((plaq c.critical μ ν x : Mat) - 1) ≤ Cdl * (α₀ + α₁) * (a0 S / sp S.L S.k (n + 1)) ^ 2 :=
        h2.trans_eq (congrArg (fun t => Cdl * (α₀ + α₁) * (a0 S / t) ^ 2) hv)
      have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
      exact h1.trans (h3.trans_eq (by ring))
    · obtain ⟨-, h1⟩ := hDJ μ x hx
      have h2 := (hcurI μ x ⟨hsub2 _ hx.1, hsub2 _ hx.2⟩ (hSix μ x hx)).2
      have hv : bondUnit (univSeq S n hn) μ x = sp S.L S.k (n + 1) := bondUnit_univSeq S n hn μ x
      have h2' : sp S.L S.k (n + 1) ^ 3 * ‖current (aC S) hG c.critical μ x‖ ≤ Cdl * (α₀ + α₁) :=
        (congrArg (fun t => t ^ 3 * ‖current (aC S) hG c.critical μ x‖) hv).symm.trans_le h2
      have h3 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hspn.le 3)
      have h4 := mul_le_mul_of_nonneg_left h2' (by norm_num : (0 : ℝ) ≤ 2)
      have e : sp S.L S.k (n + 1) ^ 3 * (2 * ‖current (aC S) hG c.critical μ x‖) =
          2 * (sp S.L S.k (n + 1) ^ 3 * ‖current (aC S) hG c.critical μ x‖) := by ring
      exact h3.trans (e.trans_le (h4.trans_eq (by ring)))
  · -- `U_{n+1,Z}(U; U) = U₀` of the chart `c₀`
    obtain ⟨-, -, -, -, -, -, -, hplaqI, hcurI⟩ := hI₀ c₀
    have hcr := chart_critical_self c₀
    have hwb := chart_wB_self c₀
    have hM₀ : derivedMinimiser S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le Z Ufull Ufull =
        supportedConfigValue TY Zf c₀.U₀ := by
      rw [hc₀, hcr, hwb]
      funext μ x
      simp only [Config.gauge, inv_one, one_mul, mul_one]
      rfl
    rw [hM₀]
    refine ⟨fun μ ν x hμν hP => ?_, fun μ x hx => ?_⟩
    · have h2 := (hplaqI μ ν x hμν ⟨hsub2 _ hP.1, hsub2 _ hP.2.1, hsub2 _ hP.2.2.1, hsub2 _ hP.2.2.2⟩).1
      have hv : plaqUnit (univSeq S n hn) μ ν x = sp S.L S.k (n + 1) := plaqUnit_univSeq S n hn μ ν x
      replace h2 : hs ((plaq (supportedConfigValue TY Zf c₀.U₀) μ ν x : Mat) - 1) ≤
          Cdl * (α₀ + α₁) * (a0 S / sp S.L S.k (n + 1)) ^ 2 :=
        h2.trans_eq (congrArg (fun t => Cdl * (α₀ + α₁) * (a0 S / t) ^ 2) hv)
      have h3 : 0 ≤ Cdl * (α₀ + α₁) * (a0 S / sp S.L S.k (n + 1)) ^ 2 := by positivity
      calc hs ((plaq (supportedConfigValue TY Zf c₀.U₀) μ ν x : Mat) - 1)
          ≤ Cdl * (α₀ + α₁) * (a0 S / sp S.L S.k (n + 1)) ^ 2 := h2
        _ ≤ 2 * Cdl * (α₀ + α₁) * (a0 S / sp S.L S.k (n + 1)) ^ 2 := by linarith only [h3]
    · have h2 := (hcurI μ x ⟨hsub2 _ hx.1, hsub2 _ hx.2⟩ (hSix μ x hx)).1
      have hv : bondUnit (univSeq S n hn) μ x = sp S.L S.k (n + 1) := bondUnit_univSeq S n hn μ x
      have h2' : sp S.L S.k (n + 1) ^ 3 * ‖current (aC S) hG (supportedConfigValue TY Zf c₀.U₀) μ x‖ ≤
          Cdl * (α₀ + α₁) :=
        (congrArg (fun t => t ^ 3 * ‖current (aC S) hG (supportedConfigValue TY Zf c₀.U₀) μ x‖) hv).symm.trans_le h2
      have h3 : 0 ≤ Cdl * (α₀ + α₁) := by positivity
      exact h2'.trans (by linarith only [h3])

end RetainedSmallField
end CoreLean

end
