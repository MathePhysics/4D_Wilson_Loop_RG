module

public import CoreLean.WilsonLoop.Core.ChainFirstBoxes
public import CoreLean.WilsonLoop.Core.OperationFirstField
public import CoreLean.WilsonLoop.Core.OperationPairForms

/-!
# The fields of the boxes at the pairs of an argument

Core, `prop:first-configuration`, `def:box-pair`: the averages of a pair in the treated components of a domain, and the fields of the boxes at these averages, are defined. For the first configuration this is in the proof of `MinimiserConstants.IsFreeDataConstants.exists_isFirstOutput` on the domain `Y₃`; the holomorphy of the field `𝐇₃` needs it on the whole domain `Y` of the pair.

* `MinimiserConstants.IsFreeDataConstants.exists_areBoxFieldsDefined`: for a pair which satisfies the hypotheses on the boxes.
* `forSmall_boxAverages_fieldAverage`, `forSmall_boxAverages`: for the pairs of an argument, with the averages in the components as moves of those of the gauge field of the chain.
* `forSmall_areBoxFieldsDefined`: **for the pairs of an argument, at small couplings**.
-/

@[expose] public section

open Finset Metric Function
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational Transports Lattices SeqDom SequenceAverages PairConcrete RetainedSmallField SequenceOperators Cubes Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The fields of the boxes are defined** (Core, `prop:first-configuration`): at a pair which is on the domain `Y ∩ (W ∪ 𝒵)` a move of a regular gauge field, and satisfies the hypotheses on the boxes. The averages of the pair in the components are moves of those of the gauge field by at most `ε`. -/
theorem MinimiserConstants.IsFreeDataConstants.exists_areBoxFieldsDefined {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {c₉ B₈ : ℝ} (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) :
    ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∀ (C : CubeSystem) (𝔫 : StageNumbers C G), 𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) (Y : Finset (C.pi n ℓ.ord_le).Idx),
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
      ∀ (U : GField G C.size) (α : ℝ), 0 ≤ α → α ≤ c →
      SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)) U ∈ regularFields (h𝒳.chainNewSeq hL) ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)) hG α →
      ∀ A : Form1 N C.size, (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)), A b.1 b.2 ∈ G.lieC) →
      ∀ W : Config N C.size, EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)) W (moveC U.toConfig ((C.spacing 0 : ℂ) • A)) →
      ∀ (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (ρ B₆ : ℝ) (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G), ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y U A z →
        ℓ.AreBoxFieldsDefined P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) Y z W ∧
          ∀ X ∈ 𝒳, X ⊆ Y → G.IsMoveOn (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) (fieldAverage C.toScales hr n ℓ.ord_le U).toConfig ε (C.complexAverages W n) := by
  obtain ⟨c₁, hc₁, C₃, hC₃, H₁⟩ := hc.exists_isMoveOn_and_matchedBoxData_eq
  obtain ⟨c₂, hc₂, H₂⟩ := hc.exists_isBoxFieldDefined
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, C₃, hC₃, fun C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y ε hε h16 h5 U α hα hαc hU A hA W hW R ρ B₆ z hbA ↦ ?_⟩
  have H := H₁ C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y ε hε (h16.trans (min_le_left _ _)) (h5.trans (min_le_left _ _)) U α hα (hαc.trans (min_le_left _ _)) hU A hA W hW R ρ B₆ z hbA
  refine ⟨{
    isAverageDefined := fun X hX hXY ↦ (H X hX hXY).2.1
    average_mem := fun X hX hXY b hb ↦ sup_comm G.complexified G.carrier ▸ (H X hX hXY).1.mem_sup hb
    isBoxFieldDefined := fun X hX hXY ↦ by
      rw [hbA.centre_eq X hX hXY]
      exact H₂ C 𝔫 h𝔫 hM₂ n ℓ P X (h𝒳 X hX) ε hε (h16.trans (min_le_right _ _)) (h5.trans (min_le_right _ _)) (fieldAverage C.toScales hr n ℓ.ord_le U) (hbA.plaq X hX hXY) (R X) ρ B₆ (C.complexAverages W n) (H X hX hXY).1
    norm_sub_one_lt := fun X hX hXY b hb ↦ by
      obtain ⟨E, -, -, hE, hEe⟩ := (H X hX hXY).2.2 7 (by norm_num) (fun h ↦ absurd h (by norm_num)) n ℓ.ord_le le_rfl b hb
      rw [hEe, mul_inv_cancel_right]
      exact norm_exp_sub_one_lt_one (by rwa [norm_I_smul]) }, fun X hX hXY ↦ (H X hX hXY).1⟩

/-- **The fields and the averages of the boxes at the pairs of an argument** (Core, `prop:first-configuration`, `def:box-pair`), on the whole domain of the pair, for small couplings: the fields of the boxes are defined, and in every treated component the averages of the pair are a move by at most `C_bρ_{1,n}` of the averages of the gauge field of the chain, whose plaquettes are at most `C_bρ_{1,n}` and at which the centre of the box is formed. -/
theorem forSmall_boxAverages_fieldAverage (B : OperationBase G) :
    ∃ Cr : OperationConstants G B → ℝ, ∀ K : OperationConstants G B, ∀ Cb : ℝ, Cr K.sizeFree ≤ Cb → ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
      ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
        (q : PairSize) (p : PairData S.Φ.D₀.toSeqDom N) (Fp : BaseForms N S.Φ.D₀.toSeqDom), S.IsMember q Cb 𝒟 Yp fc p Fp →
        S.t.1.label.AreBoxFieldsDefined (S.op n) S.ξ.treated S.A.𝔫 S.A.R S.A.size Yp S.A.centre.box (p.Ub.cast S.Φ.D₀.size_eq_N0.symm) ∧
          ∀ X ∈ S.ξ.treated, X ⊆ Yp → C.PlaqSmallOn n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) (Cb * S.Φ.ρ.ρ₁ n) (fieldAverage C.toScales B.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base) ∧
            S.A.centre.box X = S.t.1.label.boxPairCentreAt (S.op n) X S.A.𝔫 (S.A.R X) K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ (Cb * S.Φ.ρ.ρ₁ n) (fieldAverage C.toScales B.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base) ∧
            G.IsMoveOn (C.bondsWithin n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X)) (fieldAverage C.toScales B.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base).toConfig (Cb * S.Φ.ρ.ρ₁ n) (C.complexAverages (p.Ub.cast S.Φ.D₀.size_eq_N0.symm) n) := by
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le B.hL
  have HK (K : OperationConstants G B) := K.hfree.exists_areBoxFieldsDefined
  choose c₁ hc₁ C₃ hC₃ H using HK
  refine ⟨fun K ↦ max (2 * K.Cα) (2 * C₃ K), fun K Cb hCb T f c ϖ hf hϖ h₁ h₂ h₃ ↦ ?_⟩
  have hCbα : 2 * K.Cα ≤ Cb := (le_max_left _ _).trans hCb
  have hCb₃ : 2 * C₃ K.sizeFree ≤ Cb := (le_max_right _ _).trans hCb
  have hCb₀ : 0 < Cb := by linarith only [hCbα, K.hCα]
  have hf₀ : 0 < f := one_pos.trans_le hf
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (B.L : ℝ) ^ K.e := ⟨_, rfl⟩
  have hM₀ : 0 < M := hM ▸ pow_pos (Nat.cast_pos.2 hL₀) _
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (c₁ K.sizeFree) (regAvgSmallConst G B.r B.L) := ⟨_, rfl⟩
  have hm₀ : 0 < m := hm ▸ lt_min (hc₁ K.sizeFree) (regAvgSmallConst_pos G B.hr.pos hL₀)
  have hm₁ : m ≤ c₁ K.sizeFree := hm ▸ min_le_left _ _
  have hm₅ : m ≤ regAvgSmallConst G B.r B.L := hm ▸ min_le_right _ _
  have hK₀ : 0 ≤ K.Kreg := zero_le_one.trans K.hKreg
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 1 + K.Kreg * ϖ + M ^ 16 * Cb + M ^ 5 * Cb := ⟨_, rfl⟩
  have hq₁ : 0 ≤ K.Kreg * ϖ := mul_nonneg hK₀ hϖ.le
  have hq₂ : 0 ≤ M ^ 16 * Cb := by positivity
  have hq₃ : 0 ≤ M ^ 5 * Cb := by positivity
  have hQ₀ : 0 < Q := by linarith only [hQ, hq₁, hq₂, hq₃]
  have hτ : 0 < m / Q := div_pos hm₀ hQ₀
  have hle {x e : ℝ} (hx : x ≤ m / Q) (he₀ : 0 ≤ e) (he : e ≤ Q) : e * x ≤ m :=
    (mul_le_mul_of_nonneg_left hx he₀).trans ((mul_le_mul_of_nonneg_right he hτ.le).trans (mul_div_cancel₀ m hQ₀.ne').le)
  refine ((forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8).and (forSmall_width_mul_radius T hL₀ hτ)).mono fun a C hnum n S 𝒟 Yp fc q p Fp hA ↦ ?_
  obtain ⟨⟨hpos, hsm, -, -, -⟩, hwid⟩ := hnum
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hCM : (C.M : ℝ) = M := by rw [hM, CubeSystem.M, S.hCL, S.hCe]; push_cast; rfl
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  -- the radii
  have hρ₀ (i : ℕ) : S.Φ.ρ.ρ₀ i ≤ m / Q := by
    rw [S.hρ]
    exact (div_le_self (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.1.le hf).trans (hsm (min i C.k) (min_le_right _ _)).2.2.2.1
  have hρ₁ : S.Φ.ρ.ρ₁ n ≤ m / Q := by
    rw [S.hρ]
    exact (div_le_self (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.2.le hf).trans (hsm (min n C.k) (min_le_right _ _)).2.2.2.2
  have hρ₁n : 0 < S.Φ.ρ.ρ₁ n := by
    rw [S.hρ]
    exact div_pos (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.2 hf₀
  have hRρ : (C.R n : ℝ) * S.Φ.ρ.ρ₁ n ≤ m / Q := by
    rw [S.hρ]
    change (C.R n : ℝ) * (a.α₁ (min n C.k) / f) ≤ m / Q
    rw [min_eq_left hn, ← mul_div_assoc]
    exact (div_le_self (mul_nonneg (Nat.cast_nonneg _) (hpos n hn).2.2.2.2.2.le) hf).trans (hwid S.hCL n hn)
  have hreg (i : ℕ) : S.Φ.ρ.reg i = ϖ * S.Φ.ρ.ρ₀ i := by rw [S.hρ]; rfl
  have hKr : S.Φ.ρ.Kreg = K.Kreg := by rw [S.hρ]; rfl
  have hfac {i : ℕ} (hi : i ≤ p.j) : S.Φ.ρ.factor q p.j i ≤ 1 := (hv.factor_mem q hi).2
  have hQ₁ : m / Q ≤ m := div_le_self hm₀.le (by linarith only [hQ, hq₁, hq₂, hq₃])
  obtain ⟨U₀, hU₀⟩ : ∃ U₀ : GField G C.size, U₀ = (S.A.centre.chainOf S.ξ.treated fc).base := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Finset (Site C.size), T₀ = (C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated) := ⟨_, rfl⟩
  have hXP := hA.set
  have hUP := hA.gauge
  rw [← hT₀] at hXP
  rw [← hU₀] at hUP
  -- the gauge field is regular
  have hregU : SupportField.restrict T₀ U₀ ∈ regularFields (S.A.h𝒳.chainNewSeq S.A.hL) T₀ B.hG m := by
    refine IsLayerRegular.restrict_mem_regularFields S.Φ.D₀ hA.layerRegular hXP hA.domains hUP (fun i hi ↦ ?_) (fun i hi ↦ hv.factor_mul_nonneg q hi (hv.reg_nonneg i)) fun i hi ↦ ?_
    · rw [Label.AreSmallOld.chainNewSeq_Ω, chainNewΩ]
      exact ite_eq_right (not_le.2 (hA.order ▸ hi))
    · rw [hKr, hreg i]
      calc K.Kreg * (S.Φ.ρ.factor q p.j i * (ϖ * S.Φ.ρ.ρ₀ i)) ≤ K.Kreg * (ϖ * S.Φ.ρ.ρ₀ i) :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (mul_nonneg hϖ.le (hv.ρ₀_nonneg i)) (hfac hi)) hK₀
        _ = K.Kreg * ϖ * S.Φ.ρ.ρ₀ i := (mul_assoc _ _ _).symm
        _ ≤ m := hle (hρ₀ i) hq₁ (by linarith only [hQ, hq₂, hq₃])
  -- the pair is a move of the gauge field
  obtain ⟨A', hA'⟩ : ∃ A' : Form1 N C.size, A' = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom p.X) Fp.A) := ⟨_, rfl⟩
  obtain ⟨-, -, hf₃, hf₄⟩ := hA.forms hT₀ rfl hA'
  rw [← hU₀] at hf₄
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Cb * S.Φ.ρ.ρ₁ n := ⟨_, rfl⟩
  have hbox := (hA.isBoxArgument (C₃ := C₃ K.sizeFree) (ε := ε) (Y₃ := Yp) (zero_le_one.trans (hC₃ K.sizeFree)) hCb₃ hCbα hε ((hρ₀ n).trans (hQ₁.trans hm₅)) (Finset.Subset.refl Yp) hA').1
  rw [← hU₀] at hbox
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have h16 : (C.M : ℝ) ^ 16 * ε ≤ c₁ K.sizeFree := by
    rw [hCM, hε, ← mul_assoc]
    exact (hle hρ₁ hq₂ (by linarith only [hQ, hq₁, hq₃])).trans hm₁
  have h5 : (C.M : ℝ) ^ 5 * C.R n * ε ≤ c₁ K.sizeFree := by
    rw [hCM, hε, show M ^ 5 * (C.R n : ℝ) * (Cb * S.Φ.ρ.ρ₁ n) = M ^ 5 * Cb * ((C.R n : ℝ) * S.Φ.ρ.ρ₁ n) by ring]
    exact (hle hRρ hq₃ (by linarith only [hQ, hq₁, hq₂])).trans hm₁
  rw [S.hsize.2]
  have hW : EqOnBondsIn ((C.pi n S.t.1.label.ord_le).unionSites Yp ∩ (S.t.1.label.support ∪ S.t.1.label.treatedRegion S.ξ.treated)) (p.Ub.cast S.Φ.D₀.size_eq_N0.symm) (moveC U₀.toConfig ((C.spacing 0 : ℂ) • A')) :=
    fun b _ ↦ by rw [hf₄]; simp only [expMul, moveC, Pi.smul_apply, smul_smul]
  obtain ⟨hdef, hmv⟩ := H K.sizeFree C S.A.𝔫 huse S.heMc n S.t.1.label (S.op n) S.ξ.treated S.A.h𝒳 S.A.hL Yp ε (hε ▸ mul_pos hCb₀ hρ₁n) h16 h5 U₀ m hm₀.le hm₁ (hT₀ ▸ hregU) A' (fun b _ ↦ (hf₃ b.1 b.2).1) (p.Ub.cast S.Φ.D₀.size_eq_N0.symm)
    hW S.A.R (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ S.A.centre.box hbox
  refine ⟨hdef, fun X hX hXY ↦ ?_⟩
  rw [← hε]
  rw [← hU₀]
  exact ⟨hbox.plaq X hX hXY, hbox.centre_eq X hX hXY, hmv X hX hXY⟩

/-- **The fields and the averages of the boxes at the pairs of an argument** (Core, `prop:first-configuration`, `def:box-pair`), on the whole domain of the pair, for small couplings: the fields of the boxes are defined, and in every treated component the averages of the pair are a move by at most `C_bρ_{1,n}` of a gauge field with plaquettes of at most `C_bρ_{1,n}`, at which the centre of the box is formed. -/
theorem forSmall_boxAverages (B : OperationBase G) :
    ∃ Cr : OperationConstants G B → ℝ, ∀ K : OperationConstants G B, ∀ Cb : ℝ, Cr K.sizeFree ≤ Cb → ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
      ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
        (q : PairSize) (p : PairData S.Φ.D₀.toSeqDom N) (Fp : BaseForms N S.Φ.D₀.toSeqDom), S.IsMember q Cb 𝒟 Yp fc p Fp →
        S.t.1.label.AreBoxFieldsDefined (S.op n) S.ξ.treated S.A.𝔫 S.A.R S.A.size Yp S.A.centre.box (p.Ub.cast S.Φ.D₀.size_eq_N0.symm) ∧
          ∀ X ∈ S.ξ.treated, X ⊆ Yp → ∃ V : GField G (C.cellNum n), C.PlaqSmallOn n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) (Cb * S.Φ.ρ.ρ₁ n) V ∧
            S.A.centre.box X = S.t.1.label.boxPairCentreAt (S.op n) X S.A.𝔫 (S.A.R X) K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ (Cb * S.Φ.ρ.ρ₁ n) V ∧
            G.IsMoveOn (C.bondsWithin n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X)) V.toConfig (Cb * S.Φ.ρ.ρ₁ n) (C.complexAverages (p.Ub.cast S.Φ.D₀.size_eq_N0.symm) n) := by
  obtain ⟨Cr, H⟩ := forSmall_boxAverages_fieldAverage B
  refine ⟨Cr, fun K Cb hCb T f c ϖ hf hϖ h₁ h₂ h₃ ↦ (H K Cb hCb T f c ϖ hf hϖ h₁ h₂ h₃).mono fun a C h n S 𝒟 Yp fc q p Fp hA ↦ ?_⟩
  obtain ⟨hdef, hbox⟩ := h n S 𝒟 Yp fc q p Fp hA
  exact ⟨hdef, fun X hX hXY ↦ ⟨fieldAverage C.toScales B.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base, hbox X hX hXY⟩⟩

/-- **The fields of the boxes are defined at the pairs of an argument** (Core, `prop:first-configuration`), on the whole domain of the pair, for small couplings. -/
theorem forSmall_areBoxFieldsDefined (B : OperationBase G) :
    ∃ Cr : OperationConstants G B → ℝ, ∀ K : OperationConstants G B, ∀ Cb : ℝ, Cr K.sizeFree ≤ Cb → ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ →
      ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n) (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
        (q : PairSize) (p : PairData S.Φ.D₀.toSeqDom N) (Fp : BaseForms N S.Φ.D₀.toSeqDom), S.IsMember q Cb 𝒟 Yp fc p Fp →
        S.t.1.label.AreBoxFieldsDefined (S.op n) S.ξ.treated S.A.𝔫 S.A.R S.A.size Yp S.A.centre.box (p.Ub.cast S.Φ.D₀.size_eq_N0.symm) := by
  obtain ⟨Cr, H⟩ := forSmall_boxAverages B
  exact ⟨Cr, fun K Cb hCb T f c ϖ hf hϖ h₁ h₂ h₃ ↦ (H K Cb hCb T f c ϖ hf hϖ h₁ h₂ h₃).mono fun a C h n S 𝒟 Yp fc q p Fp hA ↦ (h n S 𝒟 Yp fc q p Fp hA).1⟩

end CoreLean.WilsonLoop

end
