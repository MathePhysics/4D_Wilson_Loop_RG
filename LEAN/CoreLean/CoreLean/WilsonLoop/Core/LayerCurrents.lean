module

public import CoreLean.WilsonLoop.Core.CriticalTruncate
public import CoreLean.RetainedCriticalSupportedEstimates
public import CoreLean.RegularOn

@[expose] public section

/-!
# The current of a critical configuration in the layers

Core, `lem:layer-gauge-condition`, the statement on the current: a gauge field which is critical on a support `W` for a sequence of domains, and whose plaquettes in `Ω_l` are at most
`α_l(a₀/a_l)²` with `α₀ ≤ α₁ ≤ …`, has a current of at most `Cα_l/a_l³` at the bonds of the layer `l`. The constant of a layer is that of its own scale: the bound on the current is
applied to the sequence cut off at `l` (`supportedCriticalField_truncate`).

* `IsLayerCritical`: the data.
* `exists_layer_current`: the bound at the bonds of `Ω_l`, `l ≥ 1`, and at every interior bond of the support which starts in `Ω_l`, `l ≥ 0`.
-/

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete RetainedGauge BlockFormDirichlet WalkLocal SFBounds LatticePaths BlockHolonomies
  RetainedVariational RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A gauge field which is critical on the support `W`** for the sequence `T`, with plaquettes in the domains `Ω_l`, `l ≤ m`, of at most `α_l(a₀/a_l)²`. -/
structure IsLayerCritical (hG : G.LieInput) (T : SeqDom) (α : ℕ → ℝ) (m : ℕ) (W : Set (Site (SequenceAverages.N0 T))) (U : Config N (SequenceAverages.N0 T)) : Prop where
  le : m ≤ T.k
  collar : SupportCollar T W
  real : ∀ μ x, U μ x ∈ G.carrier
  plaq : ∀ l ≤ m, PlaqBoundHS U (W ∩ T.toDomSeq.Ω l) (α l * (a0 T / sp T.L T.k l) ^ 2)
  crit : SupportedCriticalField T hG W (restrictSupport T W U)

/-- The current at an interior bond of the support is bounded by the plaquettes. -/
theorem IsLayerCritical.norm_current_zero {hG : G.LieInput} {T : SeqDom} {α : ℕ → ℝ} {m : ℕ} {W : Set (Site (SequenceAverages.N0 T))}
    {U : Config N (SequenceAverages.N0 T)} (h : IsLayerCritical hG T α m W U) {μ : Fin 4} {x : Site (SequenceAverages.N0 T)} (hx : IsInteriorBond T W μ x) :
    ‖current (aC T) hG U μ x‖ ≤ 6 * N * α 0 / a0 T ^ 3 := by
  have hη : sp T.L T.k 0 = a0 T := by simp only [sp, a0, pow_zero, one_mul]
  have hU' : U.IsGaugeField := fun i x => G.unitary _ (h.real i x)
  have hswap : ∀ {ν y}, PlaqIn W μ ν y → PlaqIn (W ∩ T.toDomSeq.Ω 0) ν μ y := fun {ν y} hP => by
    rw [T.toDomSeq.Ω_zero, inter_univ]
    exact ⟨hP.1, hP.2.2.1, hP.2.1, by rw [add_right_comm]; exact hP.2.2.2⟩
  have hP₀ : SupportCont.Six (fun ν μ y => hs ((CoreLean.plaq U ν μ y : Mat) - 1) ≤ α 0) μ x := fun ν hν => by
    have h1 := h.plaq 0 (Nat.zero_le _) ν μ x (hswap (hx.2 ν hν).1)
    have h2 := h.plaq 0 (Nat.zero_le _) ν μ (x - unit _ ν) (hswap (hx.2 ν hν).2)
    rw [hη, div_self (a0_pos T).ne', one_pow, mul_one] at h1 h2
    exact ⟨h1, h2⟩
  have hh := SupportCont.opNorm_current_le (aC T) hG U μ x (fun ν _ => G.unitary _ (h.real ν (x - unit _ ν)))
    (fun ν _ => ⟨plaq_mem_unitary hU' ν μ x, plaq_mem_unitary hU' ν μ (x - unit _ ν)⟩) hP₀
  rwa [show ‖aC T‖ = a0 T by simp only [aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos T).le]] at hh

/-- **The current of a critical configuration in the layers** (`lem:layer-gauge-condition`): there are numbers `c > 0` and `C ≥ 0`, which depend on `L` and the group, with
`a_l³‖J(U)(b)‖ ≤ Cα_l` at every interior bond `b` of the support which starts in `Ω_l`, `l ≤ m`, if `α` is nondecreasing and `α_l ≤ c`. -/
theorem exists_layer_current (hG : G.LieInput) (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (T : SeqDom), T.L = L → 4 * T.L ≤ T.R * T.L ^ T.mM → ∀ {α : ℕ → ℝ} {m : ℕ} {W : Set (Site (SequenceAverages.N0 T))}
      {U : Config N (SequenceAverages.N0 T)}, IsLayerCritical hG T α m W U → Monotone α → 0 ≤ α 0 → ∀ l ≤ m, α l ≤ c →
        (1 ≤ l → ∀ μ x, x ∈ bondsOf (T.toDomSeq.Ω l) μ → ‖current (aC T) hG U μ x‖ ≤ C * α l / sp T.L T.k l ^ 3) ∧
        ∀ μ x, x ∈ T.toDomSeq.Ω l → IsInteriorBond T W μ x → sp T.L T.k l ^ 3 * ‖current (aC T) hG U μ x‖ ≤ C * α l := by
  obtain ⟨c, CJ, hc, -, hCJ, hCurr⟩ := retained_critical_current hG hGc L hL
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
  have hN : (0 : ℝ) ≤ 6 * N := by positivity
  have hC0 : 0 ≤ CJ + 6 * N := add_nonneg hCJ hN
  refine ⟨c, (L : ℝ) ^ 3 * (CJ + 6 * N), hc, mul_nonneg (zero_le_one.trans hL1) hC0, fun T hTL hRM α m W U h hα hα0 l hl hlc => ?_⟩
  have hCC : CJ + 6 * N ≤ (L : ℝ) ^ 3 * (CJ + 6 * N) := le_mul_of_one_le_left hC0 hL1
  have hRM₂ : 2 * T.L ≤ T.R * T.L ^ T.mM := by omega
  have hαn : ∀ i, 0 ≤ α i := fun i => hα0.trans (hα (Nat.zero_le i))
  -- the bonds of a domain
  have key : ∀ i ≤ l, 1 ≤ i → ∀ μ x, x ∈ bondsOf (T.toDomSeq.Ω i) μ → ‖current (aC T) hG U μ x‖ ≤ CJ * α i / sp T.L T.k i ^ 3 := fun i hi hi1 μ x hx => by
    have hWm : SupportCollar (T.truncate i) W := fun x y hy hd => h.collar x y (by rwa [T.truncate_Ω_of_le hi1] at hy) hd
    have hcrit := supportedCriticalField_truncate hRM₂ h.collar hi1 ((hi.trans hl).trans h.le) h.crit
    have hP : ∀ j ≤ (T.truncate i).k, PlaqBoundHS (supportedConfigValue (T.truncate i) W (restrictSupport T W U)) (W ∩ (T.truncate i).toDomSeq.Ω j)
        (α i * (a0 (T.truncate i) / sp (T.truncate i).L (T.truncate i).k j) ^ 2) := fun j _ ρ ν y hy => by
      have hyW : PlaqIn W ρ ν y := ⟨hy.1.1, hy.2.1.1, hy.2.2.1.1, hy.2.2.2.1⟩
      have hEq := support_plaq_local T (supportedConfigValue T W (restrictSupport T W U)) U ρ ν y fun b hb =>
        support_config_value_on T W U b.1 b.2 ((supportPlaquetteLinks_inside T W ρ ν y).mpr hyW hb)
      have hji : j ≤ i := by
        by_contra hj
        have h1 : T.ef y ∈ (T.truncate i).Ω j := hy.1.2
        rw [T.truncate_Ω_of_lt (not_le.1 hj)] at h1
        exact h1
      have hΩ : (T.truncate i).toDomSeq.Ω j = T.toDomSeq.Ω j := by
        ext z
        exact iff_of_eq (congrArg (fun A : Set (Tor (ellT T.L T.mT)) => T.ef z ∈ A) (T.truncate_Ω_of_le hji))
      rw [hΩ] at hy
      refine (congrArg (fun V : (Matrix (Fin N) (Fin N) ℂ)ˣ => hs ((V : Mat) - 1)) hEq).le.trans ((h.plaq j ((hji.trans hi).trans hl) ρ ν y hy).trans ?_)
      exact mul_le_mul_of_nonneg_right (hα hji) (sq_nonneg _)
    have hI : ∀ ρ y, y ∈ bondsOf W ρ → supportedConfigValue (T.truncate i) W (restrictSupport T W U) ρ y ∈ G.carrier := fun ρ y hy => by
      have e : supportedConfigValue (T.truncate i) W (restrictSupport T W U) ρ y = U ρ y := support_config_value_on T W U ρ y hy
      rw [e]
      exact h.real ρ y
    have hx1 : T.ef x ∈ T.Ω i := hx.1
    have hx2 : T.ef (x + unit _ μ) ∈ T.Ω i := hx.2
    have hint := h.collar.interior hi1 hx1 hx2
    have hbond : x ∈ bondsOf (W ∩ (T.truncate i).toDomSeq.Ω i) μ := by
      refine ⟨⟨hint.1.1, ?_⟩, ⟨hint.1.2, ?_⟩⟩
      · change T.ef x ∈ (T.truncate i).Ω i
        rwa [T.truncate_Ω_of_le le_rfl]
      · change T.ef (x + unit _ μ) ∈ (T.truncate i).Ω i
        rwa [T.truncate_Ω_of_le le_rfl]
    have hJ := hCurr (T.truncate i) hTL hRM W _ (support_chart_test_support (T.truncate i) hWm hRM₂ _) hI (hαn i) ((hα hi).trans hlc) hP hcrit i
      ((hi.trans hl).trans h.le) μ x hbond
    have hstar : SupportCont.Six (PlaqIn W) μ x := fun ν hν => by
      have hsw : ∀ {y}, PlaqIn W μ ν y → PlaqIn W ν μ y := fun {y} hP => ⟨hP.1, hP.2.2.1, hP.2.1, by rw [add_right_comm]; exact hP.2.2.2⟩
      exact ⟨hsw (hint.2 ν hν).1, hsw (hint.2 ν hν).2⟩
    have e1 : supportCurrent (T.truncate i) hG W (supportedConfigValue (T.truncate i) W (restrictSupport T W U)) μ x = current (aC T) hG U μ x := by
      change supportCurrent T hG W (supportedConfigValue T W (restrictSupport T W U)) μ x = _
      rw [supportedConfigValue_restrictSupport, currentSupportExtension_current, supportCurrent_eq_at_star T hG W U μ x hstar]
    rw [e1] at hJ
    exact hJ
  have hsp : ∀ i, 0 < sp T.L T.k i ^ 3 := fun i => pow_pos (Lattices.sp_pos T.Lpos i) 3
  refine ⟨fun hl1 μ x hx => (key l le_rfl hl1 μ x hx).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hN).trans hCC) (hαn l)) (hsp l).le),
    fun μ x hx hint => ?_⟩
  have h0 := h.norm_current_zero hint
  have hη : sp T.L T.k 0 = a0 T := by simp only [sp, a0, pow_zero, one_mul]
  have hstep : ∀ i, sp T.L T.k (i + 1) ^ 3 = (L : ℝ) ^ 3 * sp T.L T.k i ^ 3 := fun i => by rw [← hTL]; simp only [sp]; ring
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · rw [hη]
    refine ((le_div_iff₀' (pow_pos (a0_pos T) 3)).1 h0).trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hCJ).trans hCC) hα0)
  obtain ⟨i, rfl⟩ : ∃ i, l = i + 1 := ⟨l - 1, by omega⟩
  -- the two ends lie in `Ω_i`, and the bound of this layer is used
  have hbd : sp T.L T.k i ^ 3 * ‖current (aC T) hG U μ x‖ ≤ (CJ + 6 * N) * α i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [hη]
      exact ((le_div_iff₀' (pow_pos (a0_pos T) 3)).1 h0).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCJ) hα0)
    · have hx2 : T.ef (x + unit _ μ) ∈ T.Ω i := by
        refine ef_mem_of_dinf_le hRM₂ hi1 (by have := h.le; omega) (x := x) hx ?_
        exact (CoreLean.dinf_add_unit x μ).trans (by have := Nat.one_le_pow (i + 1) T.L T.Lpos; omega)
      have hx1 : T.ef x ∈ T.Ω i := T.Ω_succ i hx
      exact ((le_div_iff₀' (hsp i)).1 (key i (Nat.le_succ i) hi1 μ x ⟨hx1, hx2⟩)).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN) (hαn i))
  rw [hstep, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_left (hα (Nat.le_succ i)) hC0)) (zero_le_one.trans hL1)

/-- **The constants of the currents of critical gauge fields** (`exists_layer_current`): with plaquettes of at most `α_l ≤ c` in the layers the currents are at most `Cα_l`. -/
def LayerCurrentHold (hG : G.LieInput) (L : ℕ) (c C : ℝ) : Prop :=
  ∀ (T : SeqDom), T.L = L → 4 * T.L ≤ T.R * T.L ^ T.mM → ∀ {α : ℕ → ℝ} {m : ℕ} {W : Set (Site (SequenceAverages.N0 T))}
    {U : Config N (SequenceAverages.N0 T)}, IsLayerCritical hG T α m W U → Monotone α → 0 ≤ α 0 → ∀ l ≤ m, α l ≤ c →
      (1 ≤ l → ∀ μ x, x ∈ bondsOf (T.toDomSeq.Ω l) μ → ‖current (aC T) hG U μ x‖ ≤ C * α l / sp T.L T.k l ^ 3) ∧
      ∀ μ x, x ∈ T.toDomSeq.Ω l → IsInteriorBond T W μ x → sp T.L T.k l ^ 3 * ‖current (aC T) hG U μ x‖ ≤ C * α l

omit [NeZero N] in
theorem LayerCurrentHold.mono {hG : G.LieInput} {L : ℕ} {c C C' : ℝ} (h : LayerCurrentHold hG L c C) (hC : C ≤ C') : LayerCurrentHold hG L c C' := by
  intro T hT hR α m W U hU hα h0 l hl hc
  have h1 : C * α l ≤ C' * α l := mul_le_mul_of_nonneg_right hC (h0.trans (hα (Nat.zero_le l)))
  obtain ⟨h2, h3⟩ := h T hT hR hU hα h0 l hl hc
  exact ⟨fun hl1 μ x hx => (h2 hl1 μ x hx).trans (div_le_div_of_nonneg_right h1 (pow_pos (Lattices.sp_pos T.Lpos l) 3).le), fun μ x hx hI => (h3 μ x hx hI).trans h1⟩

end CoreLean.WilsonLoop

end
