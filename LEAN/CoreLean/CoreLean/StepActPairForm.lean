/-
The operator `Γ_S` at a general pair (`def:unit-walks`(iii) of BALABAN_CORE.tex): `Σ_c ntr(μ(c)(Γ_Sν)(c)) = ⟨Cμ, Δ^{(n)}Cν⟩`
for `μ` with values in `𝔤`, and its reality, symmetry, and positivity at the background (`thm:unit-lattice`(i)).
-/
module

public import CoreLean.UnitBackgroundReal
public import CoreLean.UnitInverseForm
public import CoreLean.UnitInverseReal
public import CoreLean.CubeAsm7
public import CoreLean.GaussCondVec
public import CoreLean.LAStepFamilies
public import CoreLean.LAVgCongr
public import CoreLean.LAZGeom
public import CoreLean.ParamTermMul
public import CoreLean.LACritQuad
public import CoreLean.StepActFact

@[expose] public section

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n : ℕ}

/-- The form of the data is the sum of its values at the bonds. -/
lemma formOfDataL_sum (hn : n < S.k) {Sb : Set (Bd S n)} (hSb : Sb ⊆ bO S n)
    (μ : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) :
    formOfDataL S n Sb μ = ∑ c : LBond (oldSeq S n),
      if h : ∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) = c.1 then
        deltaB h.choose (μ c) else 0 := by
  funext m z
  rw [Finset.sum_apply, Finset.sum_apply]
  have hinj : ∀ b b' : Bd S n, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) =
      (n, levelPoint S n b'.2, b'.1) → b = b' := fun b b' h =>
    Prod.ext (congrArg (fun q => q.2.2) h) (levelPoint_injective S hn.le (congrArg (fun q => q.2.1) h))
  by_cases hb : ((m, z) : Bd S n) ∈ Sb
  · refine (formOfDataL_of_mem hn hSb μ (b := (m, z)) hb).trans ?_
    rw [Finset.sum_eq_single (lbOf hn (m, z) (hSb hb))]
    · have h : ∃ b ∈ Sb, ((n, levelPoint S n b.2, b.1) : ℕ × Tor (ellT S.L S.mT) × Fin 4) =
          (lbOf hn (m, z) (hSb hb)).1 := ⟨(m, z), hb, rfl⟩
      rw [dite_eq_left h, hinj _ (m, z) h.choose_spec.2, deltaB_apply]
      exact (ite_eq_left ⟨rfl, rfl⟩).symm
    · intro c _ hc
      split_ifs with h
      · rw [deltaB_apply]
        refine ite_eq_right fun h' => hc (Subtype.ext ?_)
        have e : h.choose = (m, z) := Prod.ext h'.1.symm h'.2.symm
        have e2 := h.choose_spec.2
        rw [e] at e2
        exact e2.symm
      · rfl
    · exact fun h => absurd (Finset.mem_univ _) h
  · refine (formOfDataL_of_not μ (b := (m, z)) hb).trans (Finset.sum_eq_zero fun c _ => ?_).symm
    split_ifs with h
    · rw [deltaB_apply]
      refine ite_eq_right fun h' => hb ?_
      have e : h.choose = (m, z) := Prod.ext h'.1.symm h'.2.symm
      rw [← e]
      exact h.choose_spec.1
    · rfl

/-- **`Σ_c ntr(μ(c)(Γ_Sν)(c)) = ⟨Cμ, Δ^{(n)}Cν⟩`** at every pair, for `μ` with values in `𝔤`. -/
theorem gammaS_pair (hn : n < S.k) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n))) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) {Sb : Set (Bd S n)} (hSb : Sb ⊆ bO S n)
    {μ : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ} (hμ : ∀ c, μ c ∈ G.lie)
    (ν : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) :
    ∑ c, ntr (μ c * GammaS hG S n ΩD U J σ Sb ν c) =
      unitBil hG S n ΩD U J σ (σ.Cmap (formOfDataL S n Sb μ)) (σ.Cmap (formOfDataL S n Sb ν)) := by
  let φ : Form1 N (nn (hS S) S.mT S.k n) →ₗ[ℂ] ℂ :=
    ((unitBilL hG S n ΩD U J σ).flip (σ.Cmap (formOfDataL S n Sb ν))) ∘ₗ CmapL σ
  show _ = φ (formOfDataL S n Sb μ)
  rw [formOfDataL_sum hn hSb μ, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  show ntr (μ c * GammaSL hG S n ΩD U J σ Sb ν c) = _
  unfold GammaSL
  simp only [LinearMap.pi_apply]
  split_ifs with h
  · have e : ∀ X : Matrix (Fin N) (Fin N) ℂ, X ∈ G.lie →
        φ (deltaB h.choose X) = ∑ a, ntr (eb hG a * X) * φ (deltaB h.choose (eb hG a)) := fun X hX => by
      conv_lhs => rw [← sum_eb_lie hG hX]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
    rw [e _ (hμ c), LinearMap.sum_apply, Finset.mul_sum, ntr_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.smulRight_apply, Matrix.mul_smul, ntr_smul, ntr_mul_comm, mul_comm]
    rfl
  · rw [LinearMap.zero_apply, mul_zero, map_zero]
    simp [ntr]

lemma hs2_pos_of_ne {X : Matrix (Fin N) (Fin N) ℂ} (hX : X ≠ 0) : 0 < hs2 X := by
  refine lt_of_le_of_ne (hs2_nonneg X) fun h => hX ?_
  rw [hs2_eq_sum] at h
  have hN : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  have h1 := (mul_eq_zero.1 h.symm).resolve_left hN.ne'
  ext i j
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (X i j)).1 h1 j
    (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (X i j)).1 h2 i (Finset.mem_univ i))

/-- **`Γ_S` at the background is real, symmetric, and positive** (`thm:unit-lattice`(i)), and the setting is real. The constants depend on `L`, `G`,
and `r_M`. -/
theorem gammaS_background (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) {rM : ℝ} (hrM : 0 < rM) :
    ∃ (M₁ a₉ : ℝ), 0 < a₉ ∧ ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ (S.L : ℝ) ^ S.mM → 27 ≤ S.R →
      S.Ω (n + 2) = ∅ → (oldSeq S n).IsWide Set.univ →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 < α → RegularField S hG U α → (S.L : ℝ) ^ S.mM * α ≤ a₉ →
    ∀ {r : ℝ}, 0 < r →
      (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
        (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) → rM ≤ r / (16 * Lr (hS S)) →
    ∀ (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = averaged S U n → (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) →
      (∀ b, b ∈ σ.bset ↔ b ∈ bOext S n) → ∀ {Sb : Set (Bd S n)}, Sb ⊆ bStarO S n →
    let Γ := GammaS hG S n Set.univ U (current (PairConcrete.aC (oldSeq S n)) hG U) σ Sb
    σ.IsReal ∧ (∀ μ ∈ realOn hG (sBondSet S n Sb), ∀ c, Γ μ c ∈ G.lie) ∧
    (∀ μ ∈ realOn hG (sBondSet S n Sb), ∀ ν ∈ realOn hG (sBondSet S n Sb), formB (Γ μ) ν = formB μ (Γ ν)) ∧
    ∀ μ ∈ realOn hG (sBondSet S n Sb), μ ≠ 0 → 0 < formB (Γ μ) μ := by
  have hh : 1 ≤ hS R₀ := by have := SequenceAverages.L_eq R₀; have := R₀.three_le_L; omega
  obtain ⟨M₂, R₂, ϱ₂, γ₀, a₂, hγ₀, ha₂, H2⟩ :=
    unit_lattice_i_final hG hGc hconn (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) R₀ hrM
  obtain ⟨M₃, R₃, ϱ₃, a₃, ha₃, H3⟩ := unitBil_background hG hGc hconn R₀
  obtain ⟨εR, hεR, hReg⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc (hS R₀) hh
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
  refine ⟨((M₂ + M₃ + 6 * R₀.L * R₂ * M₂ + 6 * R₀.L * R₃ * M₃ + 4 * R₀.L : ℕ) : ℝ) + |ϱ₂| + |ϱ₃|,
    min (min a₂ a₃) (εR / (R₀.L : ℝ) ^ (2 : ℕ)), lt_min (lt_min ha₂ ha₃) (by positivity), ?_⟩
  intro S n hSL hn hM hR hΩ hW U α hα hU hMα r hr hLog hrMG σ hσ hcs hbs Sb hSb Γ
  have hhS : hS S = hS R₀ := hS_eq_of_L hSL
  have hM' : ((M₂ + M₃ + 6 * S.L * R₂ * M₂ + 6 * S.L * R₃ * M₃ + 4 * S.L : ℕ) : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
    push_cast at hM ⊢
    rw [hSL] at hM ⊢
    linarith only [hM, abs_nonneg ϱ₂, abs_nonneg ϱ₃]
  have hMn : M₂ + M₃ + 6 * S.L * R₂ * M₂ + 6 * S.L * R₃ * M₃ + 4 * S.L ≤ S.L ^ S.mM := by exact_mod_cast hM'
  have hRM : S.L ^ S.mM ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ (by omega)
  have hϱ : |ϱ₂| + |ϱ₃| ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : ((S.L ^ S.mM : ℕ) : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
    have h2 : (0 : ℝ) ≤ ((M₂ + M₃ + 6 * R₀.L * R₂ * M₂ + 6 * R₀.L * R₃ * M₃ + 4 * R₀.L : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at h1 h2 hM ⊢
    linarith only [h1, h2, hM]
  have hMα' : ((S.L ^ S.mM : ℕ) : ℝ) * α ≤ min (min a₂ a₃) (εR / (R₀.L : ℝ) ^ (2 : ℕ)) := by push_cast; exact hMα
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hαε : (S.L : ℝ) ^ (2 : ℕ) * α ≤ εR := by
    have h1 : α ≤ εR / (R₀.L : ℝ) ^ (2 : ℕ) :=
      (le_mul_of_one_le_left hα.le hM1).trans (hMα.trans (min_le_right _ _))
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (R₀.L : ℝ) ^ (2 : ℕ))).1 h1
    rw [hSL]; linarith only [h2]
  have hReg' : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) εR := by rw [hhS]; exact hReg
  have hhS1 : 1 ≤ hS S := by rw [hhS]; exact hh
  have hmT : 1 ≤ S.mT := S.one_le_mT
  have hVG : ∀ b ∈ bOext S n, averaged S U n b.1 b.2 ∈ G.carrier := fun b hb =>
    averaged_mem_G_bOext S hG U hReg' hU hα.le hαε (by omega) hn hb
  have hreal : σ.IsReal := fun b hb => by
    rw [hσ]
    rcases hb with hb | ⟨-, c, hc, hbc⟩
    · exact hVG b ((hbs b).1 hb)
    · exact hVG b (Or.inr ⟨c, (hcs c).1 hc, hbc⟩)
  obtain ⟨hc, hbS⟩ := setting_hyps hcs hbs
  have hSbO : Sb ⊆ bO S n := fun b hb => Set.sdiff_subset (hSb hb)
  have hoff : ∀ μ : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ, ∀ μ' z, (μ', z) ∉ bStarO S n →
      formOfDataL S n Sb μ μ' z = 0 := fun μ μ' z h => formOfDataL_of_not μ (b := (μ', z)) fun h' => h (hSb h')
  have hCl : ∀ X : Form1 N (nn (hS S) S.mT S.k n), (∀ μ z, X μ z ∈ G.lie) → ∀ μ z, σ.Cmap X μ z ∈ G.lie :=
    fun X hX => Cmap_mem_lie σ hhS1 hmT hn hG hGc hreal hLog hrM hrMG hX
  have hC0 : ∀ X : Form1 N (nn (hS S) S.mT S.k n), (∀ μ z, (μ, z) ∉ bStarO S n → X μ z = 0) →
      ∀ μ z, (μ, z) ∉ bO S n → σ.Cmap X μ z = 0 := fun X hX μ z h => by
    rw [Cmap_eq_CmapV_of σ hc hbS X hX]; exact CmapV_supp hn σ.Vref X μ z h
  have key := H3 S n hSL hn (by omega) ((by omega : 6 * S.L * R₃ * M₃ ≤ S.L ^ S.mM).trans hRM)
    ((le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hϱ)) hW U α hα hU
    (hMα'.trans ((min_le_left _ _).trans (min_le_right _ _))) hrM hLog hrMG σ hσ hreal
  have hsm : ∀ z : ℂ, z.im = 0 → ∀ X : Matrix (Fin N) (Fin N) ℂ, X ∈ G.lie → z • X ∈ G.lie := fun z hz X hX => by
    rw [show z = ((z.re : ℝ) : ℂ) from Complex.ext rfl hz]
    exact G.smul_mem_lie hX _
  have hΓ : ∀ μ, (∀ c, μ c ∈ G.lie) → ∀ c, Γ μ c ∈ G.lie := fun μ hμ c => by
    show GammaSL hG S n Set.univ U _ σ Sb μ c ∈ G.lie
    unfold GammaSL
    simp only [LinearMap.pi_apply]
    split_ifs with h
    · rw [LinearMap.sum_apply]
      refine CoreLean.GaugeGroup.LieInput.sum_mem hG _ fun a _ => ?_
      rw [LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.comp_apply]
      have hδ : ∀ μ' z, deltaB h.choose (eb hG a) μ' z ∈ G.lie := deltaB_mem_lie' (eb_lie hG a) _
      have hδ0 : ∀ μ' z, (μ', z) ∉ bStarO S n → deltaB h.choose (eb hG a) μ' z = 0 := fun μ' z h' => by
        rw [deltaB_apply]
        refine ite_eq_right fun h'' => h' ?_
        have e : h.choose = (μ', z) := Prod.ext h''.1.symm h''.2.symm
        rw [← e]; exact hSb h.choose_spec.1
      have h0 := (key _ _ (hCl _ hδ) (hCl _ (formOfDataL_mem_lie S n Sb hμ)) (hC0 _ hδ0) (hC0 _ (hoff μ))).1
      exact hsm _ h0 _ (eb_lie hG a)
    · exact G.zero_mem_lie
  have hpair : ∀ μ ν : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lie) →
      formB μ (Γ ν) = (unitBil hG S n Set.univ U (current (PairConcrete.aC (oldSeq S n)) hG U) σ
        (σ.Cmap (formOfDataL S n Sb μ)) (σ.Cmap (formOfDataL S n Sb ν))).re := fun μ ν hμ => by
    rw [← gammaS_pair hG hn Set.univ U _ σ hSbO hμ ν, Complex.re_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [herm_of_lie (hμ c)]
  have hcomm : ∀ μ ν : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lie) → (∀ c, ν c ∈ G.lie) →
      formB μ ν = formB ν μ := fun μ ν hμ hν =>
    Finset.sum_congr rfl fun c _ => by rw [herm_of_lie (hμ c), herm_of_lie (hν c), ntr_mul_comm]
  have hform : ∀ μ, (∀ c, μ c ∈ G.lie) → ∀ μ' z, formOfDataL S n Sb μ μ' z ∈ G.lie :=
    fun μ hμ => formOfDataL_mem_lie S n Sb hμ
  refine ⟨hreal, fun μ hμ => hΓ μ hμ.2, fun μ hμ ν hν => ?_, fun μ hμ h0 => ?_⟩
  · rw [hcomm _ _ (hΓ μ hμ.2) hν.2, hpair ν μ hν.2, hpair μ ν hμ.2,
      (key _ _ (hCl _ (hform ν hν.2)) (hCl _ (hform μ hμ.2)) (hC0 _ (hoff ν)) (hC0 _ (hoff μ))).2]
  · rw [hcomm _ _ (hΓ μ hμ.2) hμ.2, hpair μ μ hμ.2]
    let σ₀ := bgSetting (rM := rM) S n hn (averaged S U n) σ.u σ.A
      (fun c hc' => by rw [← hσ]; exact coordBondHyp σ hhS1 hmT hn ((hcs c).2 hc')) hVG
    have h1 := H2 S n hSL hn (by omega) ((by omega : 6 * S.L * R₂ * M₂ ≤ S.L ^ S.mM).trans hRM)
      ((le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hϱ)) hΩ Set.univ hW (Or.inl rfl)
      (fun _ _ => Set.mem_univ _) U α hα hU (hMα'.trans ((min_le_left _ _).trans (min_le_left _ _))) hr hLog hrMG σ₀ rfl
      bgSetting_cset bgSetting_bset bgSetting_isReal (formOfDataL S n Sb μ) (hform μ hμ.2)
    have eC : σ₀.Cmap (formOfDataL S n Sb μ) = σ.Cmap (formOfDataL S n Sb μ) := by
      rw [Cmap_eq_CmapV_of σ hc hbS _ (hoff μ), Cmap_eq_CmapV_of σ₀ bgSetting_cset_eq
        (fun b hb => (bgSetting_bStar_iff b).2 hb) _ (hoff μ), hσ]
      rfl
    have eF : unitForm hG S n Set.univ U (current (PairConcrete.aC (oldSeq S n)) hG U) σ₀ (σ₀.Cmap (formOfDataL S n Sb μ)) =
        unitBil hG S n Set.univ U (current (PairConcrete.aC (oldSeq S n)) hG U) σ (σ.Cmap (formOfDataL S n Sb μ))
          (σ.Cmap (formOfDataL S n Sb μ)) := by
      rw [eC]
      refine (unitBil_eq_unitBilV hG σ₀ bgSetting_cset_eq Set.univ _ _ _ _).trans ?_
      refine Eq.trans ?_ (unitBil_eq_unitBilV hG σ hc Set.univ _ _ _ _).symm
      rw [hσ]
      rfl
    have hsum : ∑ b ∈ Finset.univ.filter (· ∈ σ₀.bStar), hs2 (formOfDataL S n Sb μ b.1 b.2) =
        ∑ c ∈ Finset.univ.filter (· ∈ sBondSet S n Sb), hs2 (μ c) :=
      (Finset.sum_congr (Finset.filter_congr fun b _ => bgSetting_bStar_iff b) fun _ _ => rfl).trans
        (sum_hs2_formOfData S n hn Sb hSb μ)
    rw [eF, hsum] at h1
    refine lt_of_lt_of_le (mul_pos hγ₀ ?_) h1
    obtain ⟨c, hc'⟩ := Function.ne_iff.1 h0
    have hcS : c ∈ sBondSet S n Sb := by
      by_contra h
      refine hc' ?_
      rw [← congrFun hμ.1 c, restr_apply]
      exact ite_eq_right h
    exact Finset.sum_pos' (fun _ _ => hs2_nonneg _) ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcS⟩, hs2_pos_of_ne hc'⟩

end WalkFamilies
end CoreLean
