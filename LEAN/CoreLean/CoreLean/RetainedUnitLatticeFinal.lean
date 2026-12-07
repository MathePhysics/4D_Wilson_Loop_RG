import CoreLean.RetainedUnitLatticeStageC
import CoreLean.RetainedPlaquetteFieldsUniform
import CoreLean.SeqDomExponents

/-! # `thm:unit-lattice`(i): the positivity at the background, with every input discharged

The constants are chosen once and in this order (`SECTION10_PLAN.md`, step 1(c)): the Landau theorem
(`retained_landau_operators`), Stage B, the Landau side, the reality and the chart data at the reblock, the
plaquette-fields lemma (`retained_plaquette_fields`, block exponent `m₁` above the thresholds of the Landau theorem and
of the chart data), the regional averages, and the step theorems of the circulations and of the pairs. The setting's
conditions are those of the core: `M ≥ M₁`, `RM ≥ 6LR₁M₁`, `RM ≥ ϱ`, a wide Dirichlet domain of cells, and `Mα₀ ≤ a₉`
for the regularity constant `α₀` of the background. The torus needs no condition beyond `M ≤ L^{m_T}` of `def:sequence`:
the threshold is `M₁ = L^{m₁+3}`, so that the reblock to the block size `L^{m₁}` fits ten times into the torus
(`SeqDom.ten_mul_pow_lt_pow_mT`). -/

open scoped Matrix.Norms.L2Operator Matrix

set_option maxRecDepth 20000

namespace CoreLean

namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Lattices SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete WalkLocal CompressedInverse
  MultiscaleAverages

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

omit [NeZero N] in
lemma hS_eq_of_L {S R₀ : SeqDom} (h : S.L = R₀.L) : hS S = hS R₀ := by
  unfold SequenceAverages.hS; rw [h]

omit [NeZero N] in
lemma r1_eq_of_L {S R₀ : SeqDom} (h : S.L = R₀.L) (a b : ℝ) :
    (S.toContSeq).r1 a b = (R₀.toContSeq).r1 a b := by
  unfold Summation.ContSeq.r1
  simp only [SeqDom.toContSeq, h]

omit [NeZero N] in
lemma c1_eq_of_L {S R₀ : SeqDom} (h : S.L = R₀.L) (a b : ℝ) :
    (S.toContSeq).c1 a b = (R₀.toContSeq).c1 a b := by
  unfold Summation.ContSeq.c1
  simp only [SeqDom.toContSeq, h]

open Classical in
/-- **`thm:unit-lattice`(i) at the background, every input discharged**: there are `M₁, R₁, ϱ` (the setting's
constants) and `γ₁ > 0`, `a₉ > 0`, depending on `L`, `G` and the radius `r_M` of the coordinate setting only, such
that for every step with `M ≥ M₁`, `RM ≥ 6LR₁M₁`, `RM ≥ ϱ`, `Ω_{n+2} = ∅`, a wide Dirichlet domain of cells
containing the `3a_{n+1}`-neighbourhood of `Ω_{n+1}`, a background `U` regular with `α₀ > 0`, `Mα₀ ≤ a₉`, and the
coordinate setting `σ` with `V^{(n)} = M^n(U)`, every `B` with values in `𝔤`, vanishing off `𝖻(𝒪)`, with `Q̃B = 0` on
`𝖼(𝒪)`, satisfies `re⟨B, Δ^{(n)}B⟩ ≥ γ₁Σ_{𝖻(𝒪)}|B(b)|²`. -/
theorem unit_lattice_i_bg (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    {rM : ℝ} (hrM : 0 < rM) :
    ∃ (M₁ R₁ : ℕ) (ϱ γ₁ a₉ : ℝ), 0 < γ₁ ∧ 0 < a₉ ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → S.Ω (n + 2) = ∅ →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) c) →
      (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RetainedGauge.RegularField S hG U α₀ →
      ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a₉ →
    ∀ {r : ℝ}, 0 < r →
      (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
        (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) →
    ∀ (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = RetainedGauge.averaged S U n →
    ∀ (B : Form1 N (nn (hS S) S.mT S.k n)), (∀ μ z, B μ z ∈ G.lie) →
      (∀ ν z, (ν, z) ∉ bO S n → B ν z = 0) → (∀ c ∈ cO S n, σ.Qt B c = 0) →
      γ₁ * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
        (unitForm hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ B).re := by
  -- the constants, in the order of choices
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  set h := hS R₀ with hhdef
  have hLh : R₀.L = 2 * h + 1 := SequenceAverages.L_eq R₀
  have hh1 : 1 ≤ h := by omega
  obtain ⟨M₁L, R₁L, -, h21L, ϱL, hT⟩ := retained_landau_operators R₀ G hGc hG hconn
    (ā₀ := 1) (cPair := 1) (c₄ := 1) (cRS := 1) (cDiv := 1) one_pos one_pos one_pos one_pos one_pos
  obtain ⟨a₂, δ, B₁, ha₂, hδ, hB₁, hstB⟩ := unit_lattice_i_stageB hG hT
  obtain ⟨a₂', δ', B', ha₂', hδ', hB', Bβ', hside⟩ := landau_side_reblock hG hT
  obtain ⟨a₃, m₃, ha₃, hrealS⟩ := reality_side_reblock hG hGc hconn hL3 hT
  obtain ⟨a₄, m₄, ha₄, hsymS⟩ := delta2_symm_reblock hG hGc hconn R₀.L hL3
  obtain ⟨a₅, m₅, ha₅, hQrS⟩ := Qreal_reblock hG hGc hconn R₀.L hL3
  obtain ⟨a₆, m₆, ha₆, hQgS⟩ := Qgood_reblock hG hGc hconn R₀.L hL3
  have hexL : ∃ m, M₁L ≤ R₀.L ^ m := ⟨M₁L, (Nat.lt_pow_self (by omega : 1 < R₀.L)).le⟩
  obtain ⟨m₁, R₁P, ρP, cBox, BBox, hmMin, hm₁2, h21P, hρP, hcBox, hBBox, -, hFields⟩ :=
    RetainedVariational.retained_plaquette_fields R₀ hG hGc hconn (max (Nat.find hexL) (max m₃ (max m₄ (max m₅ m₆))))
  obtain ⟨c₅, B₂, a₇, B_H, C₆, a₈, B₅, -, -, -, -, -, -, -, hF⟩ := hFields
  obtain ⟨εP, hεP, hRegP⟩ := RetainedRegionalRegularAverages.retained_regional_plaq_averages G hGc h hh1
  obtain ⟨εR, hεR, hRegR⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc h hh1
  obtain ⟨c₀c, Kc, hc₀c, hKc, hcircS⟩ := hcirc_step hG h hGc hN hh1
  obtain ⟨c₀p, hc₀p, hpairsS⟩ := hpairs_step hG hGc h hh1
  -- the numbers of the conclusion
  set Lr' : ℝ := (R₀.L : ℝ) with hLr'
  have hLr0 : (0 : ℝ) < Lr' := by rw [hLr']; exact_mod_cast R₀.Lpos
  set Cpf : ℝ := RetainedVariational.retainedPlaquetteCoefficient R₀.L R₁P BBox with hCpf
  have hCpf1 : 1 ≤ Cpf := le_max_left _ _
  set bP : ℝ := (20 * Lr' + 3 * R₁P) * Lr' ^ m₁ * Lr' ^ 3 with hbP
  have hbP0 : 0 < bP := by rw [hbP]; positivity
  set c₁ : ℝ := (R₀.toContSeq).c1 1 δ with hc₁
  set cV : ℝ := (R₀.toContSeq).c1 1 δ' with hcV
  set cW : ℝ := Lr' * (R₀.toContSeq).c1 1 (δ' / 4) with hcW
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; unfold Summation.ContSeq.c1; positivity
  have hcV0 : 0 ≤ cV := by rw [hcV]; unfold Summation.ContSeq.c1; positivity
  have hcW0 : 0 ≤ cW := by rw [hcW]; unfold Summation.ContSeq.c1; positivity
  set k₁ : ℝ := (N : ℝ) ^ 2 * (144 * (252 * ((N : ℝ) * Real.sqrt N) * Real.sqrt N * Lr' ^ 2)) with hk₁
  set k₂ : ℝ := (N : ℝ) ^ 2 * (B' * Lr' ^ 3 * Real.exp (δ' * (5 * Lr')) * cV) with hk₂
  set K₃ : ℝ := k₁ + k₂ with hK₃
  set K₄ : ℝ := 1024 * N * Cerr h / 30 * (Real.pi / 2 * (Real.sqrt N * (6 * h + 5) * 2)) with hK₄
  set K₆ : ℝ := 64 * N * B' * cW * (16 * Lr h ^ 3 / r0 h rM ^ 2) * Lr' ^ 3 with hK₆
  set γ' : ℝ := 1 / (30 * (2 ^ 17 * ((2 * h + 1 : ℕ) : ℝ) ^ 16)) with hγ'
  have hγ'0 : 0 < γ' := by rw [hγ']; positivity
  have hk₁0 : 0 ≤ k₁ := by rw [hk₁]; positivity
  have hk₂0 : 0 ≤ k₂ := by rw [hk₂]; positivity
  have hK₃0 : 0 ≤ K₃ := by rw [hK₃]; positivity
  have hK₄0 : 0 ≤ K₄ := by rw [hK₄]; have := Cerr_nonneg h; positivity
  have hK₆0 : 0 ≤ K₆ := by
    rw [hK₆]; have := r0_pos (h := h) hrM; unfold Lr; positivity
  set Kall : ℝ := (N : ℝ) ^ 2 * (B₁ * c₁) * ((81 / 64) * K₃ + Kc) with hKall
  have hKall0 : 0 ≤ Kall := by rw [hKall]; positivity
  set Ksum : ℝ := K₄ / 16 + Kall / 2 + K₆ with hKsum
  have hKsum0 : 0 ≤ Ksum := by rw [hKsum]; positivity
  -- the smallness threshold
  set a₉ : ℝ := min (min (min (cBox / bP) (min a₂ (min a₂' a₃) / (Cpf + Lr' ^ 3)))
      (min (min a₄ (min a₅ a₆) / Cpf) (min (1 / (2 * Real.sqrt N + 1)) (min εP (εR / Lr' ^ 2)))))
      (min (min c₀c c₀p) (min (1 / (2 * Kall + 1)) (min ((γ' / 32) / (Ksum + 1)) 1))) with ha₉
  have ha₉0 : 0 < a₉ := by
    rw [ha₉]
    have h1 : 0 < min a₂ (min a₂' a₃) := lt_min ha₂ (lt_min ha₂' ha₃)
    have h2 : 0 < min a₄ (min a₅ a₆) := lt_min ha₄ (lt_min ha₅ ha₆)
    refine lt_min (lt_min (lt_min (div_pos hcBox hbP0) (div_pos h1 (by positivity)))
      (lt_min (div_pos h2 (by positivity)) (lt_min (by positivity) (lt_min hεP (div_pos hεR (by positivity))))))
      (lt_min (lt_min hc₀c hc₀p) (lt_min (by positivity) (lt_min (div_pos (by positivity) (by positivity)) one_pos)))
  refine ⟨R₀.L ^ (m₁ + 3), max R₁L R₁P, max ϱL (max ρP (max ((R₀.toContSeq).r1 1 δ) (max ((R₀.toContSeq).r1 1 δ')
      (max ((R₀.toContSeq).r1 1 (δ' / 4)) (4 * Real.log R₀.L / δ'))))), γ' / 32, a₉, by positivity, ha₉0, ?_⟩
  intro S n hSL hn hMM hRM6 hϱ hΩ2 ΩD hW hcells hΩD U α₀ hα₀ hU hMα r hr hLog σ hσ B hB hB0 hQ
  -- the step: block exponents, separations, sizes
  have hhS : hS S = h := hS_eq_of_L hSL
  have hL3S : 3 ≤ S.L := S.three_le_L
  have hLS : (S.L : ℝ) = Lr' := by rw [hLr']; exact_mod_cast hSL
  have hLpos : 0 < S.L := S.Lpos
  have hMM' : S.L ^ (m₁ + 3) ≤ S.L ^ S.mM := by rwa [← hSL] at hMM
  have hm₁M3 : m₁ + 3 ≤ S.mM := S.le_mM_of_pow_le hMM'
  have hm₁M : m₁ ≤ S.mM := by omega
  have hmMT : S.mM ≤ S.mT := S.mM_le
  have hmL : Nat.find hexL ≤ m₁ := le_trans (le_max_left _ _) hmMin
  have hm₃ : m₃ ≤ m₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmMin
  have hm₄ : m₄ ≤ m₁ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hmMin
  have hm₅ : m₅ ≤ m₁ := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hmMin
  have hm₆ : m₆ ≤ m₁ := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hmMin
  have hM1S : M₁L ≤ S.L ^ m₁ := by
    rw [hSL]; exact (Nat.find_spec hexL).trans (Nat.pow_le_pow_right R₀.Lpos hmL)
  have hRMm : 6 * S.L * max R₁L R₁P * S.L ^ m₁ ≤ S.R * S.L ^ S.mM :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLpos (Nat.le_add_right m₁ 3))).trans
      (by rw [hSL] at hRM6 ⊢; exact hRM6)
  have hR1pos : 4 ≤ max R₁L R₁P := le_trans (by omega) (le_max_left _ _)
  have hRm : R₁L * S.L ^ m₁ ≤ S.R * S.L ^ S.mM := by
    calc R₁L * S.L ^ m₁ ≤ max R₁L R₁P * S.L ^ m₁ := Nat.mul_le_mul_right _ (le_max_left _ _)
      _ ≤ 6 * S.L * max R₁L R₁P * S.L ^ m₁ :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
      _ ≤ _ := hRMm
  have hLm1 : 1 ≤ S.L ^ m₁ := Nat.one_le_pow _ _ hLpos
  have hbig : 6 * S.L * 4 * 1 ≤ 6 * S.L * max R₁L R₁P * S.L ^ m₁ :=
    Nat.mul_le_mul (Nat.mul_le_mul_left (6 * S.L) hR1pos) hLm1
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hRM5n : 5 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hRM5 : (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM5n
  have hϱL : ϱL ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (le_max_left _ _).trans hϱ
  have h10' : 10 * S.L ^ m₁ < S.L ^ S.mT := S.ten_mul_pow_lt_pow_mT hMM'
  have h21R : 21 * S.L ≤ (retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (retained_base_cells (S := oldSeq S n) hm₁M)).R := by
    show 21 * S.L ≤ S.R * S.L ^ (S.mM - m₁)
    have e : S.R * S.L ^ S.mM = S.R * S.L ^ (S.mM - m₁) * S.L ^ m₁ := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm₁M]
    rw [e] at hRMm
    have h6 := Nat.le_of_mul_le_mul_right hRMm (pow_pos hLpos m₁)
    have h7 := Nat.mul_le_mul_left (6 * S.L) hR1pos
    nlinarith only [h6, h7]
  have hnl : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l := by
    intro l
    unfold nn
    rw [← SequenceAverages.L_eq]
    have h2 : S.L ^ 2 ≤ S.L ^ (S.mT + (S.k - l)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hLe := SequenceAverages.L_eq S
    nlinarith only [h2, hLe, hL3S]
  have hn8 : 4 * hS S + 8 ≤ nn (hS S) S.mT S.k n := by
    unfold nn
    rw [← SequenceAverages.L_eq]
    have h2 : S.L ^ 2 ≤ S.L ^ (S.mT + (S.k - n)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hLe := SequenceAverages.L_eq S
    nlinarith only [h2, hLe, hL3S]
  have hh1S : 1 ≤ hS S := by rw [hhS]; exact hh1
  have hmT1 : 1 ≤ S.mT := S.one_le_mT
  -- the reblock
  have hWR := (isWide_reblock (oldSeq S n) m₁ hm₁M (retained_base_cells (S := oldSeq S n) hm₁M) ΩD).2 hW
  have hDR := fun (hM' : 12 ≤ S.L ^ m₁) (hR' : 12 * S.L ≤ (retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (retained_base_cells (S := oldSeq S n) hm₁M)).R) =>
    gridDirichlet_reblock (oldSeq S n) m₁ hm₁M (retained_base_cells (S := oldSeq S n) hm₁M) hcells hM' hR'
  have hUold := regularField_oldSeq hG S n hU
  -- numerics of the smallness
  have hM1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hLpos
  have hα₀a : α₀ ≤ a₉ := le_trans (le_mul_of_one_le_left hα₀.le hM1) hMα
  have hLmα : (S.L : ℝ) ^ m₁ * α₀ ≤ a₉ := by
    have : (S.L : ℝ) ^ m₁ ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
      push_cast; exact pow_le_pow_right₀ (by exact_mod_cast hLpos) hm₁M
    exact le_trans (mul_le_mul_of_nonneg_right this hα₀.le) hMα
  have hmin : ∀ {x y z : ℝ}, x ≤ min y z → x ≤ y ∧ x ≤ z := fun h' => ⟨h'.trans (min_le_left _ _),
    h'.trans (min_le_right _ _)⟩
  obtain ⟨hA1, hA2⟩ := hmin (le_refl a₉)
  obtain ⟨hA11, hA12⟩ := hmin hA1
  obtain ⟨hA111, hA112⟩ := hmin hA11
  obtain ⟨hA121, hA122⟩ := hmin hA12
  obtain ⟨hA1221, hA1222⟩ := hmin hA122
  obtain ⟨hA12221, hA12222⟩ := hmin hA1222
  obtain ⟨hA21, hA22⟩ := hmin hA2
  obtain ⟨hA211, hA212⟩ := hmin hA21
  obtain ⟨hA221, hA222⟩ := hmin hA22
  obtain ⟨hA2221, hA2222⟩ := hmin hA222
  have hCL0 : 0 < Cpf + Lr' ^ 3 := by positivity
  set α' : ℝ := Cpf * α₀ with hα'
  set γJ : ℝ := (S.L : ℝ) ^ 3 * α₀ with hγJ
  have hα'0 : 0 ≤ α' := by positivity
  have hγJ0 : 0 ≤ γJ := by positivity
  have hsm2 : (S.L : ℝ) ^ m₁ * α' + γJ ≤ min a₂ (min a₂' a₃) := by
    have e1 : (S.L : ℝ) ^ m₁ * α' = Cpf * ((S.L : ℝ) ^ m₁ * α₀) := by rw [hα']; ring
    have e2 : γJ ≤ Lr' ^ 3 * a₉ := by rw [hγJ, hLS]; exact mul_le_mul_of_nonneg_left hα₀a (by positivity)
    have e3 : Cpf * ((S.L : ℝ) ^ m₁ * α₀) ≤ Cpf * a₉ := mul_le_mul_of_nonneg_left hLmα (by positivity)
    have e4 := (le_div_iff₀ hCL0).1 hA112
    rw [e1]; linarith only [e2, e3, e4]
  obtain ⟨hsmA, hsmB⟩ := hmin hsm2
  obtain ⟨hsmB1, hsmB2⟩ := hmin hsmB
  have hsm4 : (S.L : ℝ) ^ m₁ * α' ≤ min a₄ (min a₅ a₆) := by
    have e1 : (S.L : ℝ) ^ m₁ * α' = Cpf * ((S.L : ℝ) ^ m₁ * α₀) := by rw [hα']; ring
    have e3 : Cpf * ((S.L : ℝ) ^ m₁ * α₀) ≤ Cpf * a₉ := mul_le_mul_of_nonneg_left hLmα (by positivity)
    have e4 := (le_div_iff₀ (by positivity : (0 : ℝ) < Cpf)).1 hA121
    rw [e1]; linarith only [e3, e4]
  obtain ⟨hsm4a, hsm4b⟩ := hmin hsm4
  obtain ⟨hsm5, hsm6⟩ := hmin hsm4b
  have hbox : bP * α₀ ≤ cBox := by
    have := (le_div_iff₀ hbP0).1 (hα₀a.trans hA111); linarith
  have hsN : Real.sqrt N * α₀ ≤ 1 / 2 := by
    have h1 := hα₀a.trans hA1221
    have hs0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1, hα₀]
  have hαP : α₀ ≤ εP := hα₀a.trans hA12221
  have hαR : (S.L : ℝ) ^ 2 * α₀ ≤ εR := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < Lr' ^ 2)).1 (hα₀a.trans hA12222)
    rw [hLS]; linarith
  have hαc : α₀ ≤ c₀c := hα₀a.trans hA211
  have hαp : α₀ ≤ c₀p := hα₀a.trans hA212
  have hα1 : α₀ ≤ 1 := hα₀a.trans hA2222
  -- the reblock regularity (`lem:plaquette-fields`)
  have hFapp := hF (oldSeq S n) hSL hm₁M (by
      refine max_le ((le_max_left _ _).trans ((le_max_right _ _).trans hϱ)) ?_
      have : 6 * S.L * R₁P * S.L ^ m₁ ≤ S.R * S.L ^ S.mM :=
        le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_right _ _))) hRMm
      have hc : ((6 * S.L * R₁P * S.L ^ m₁ : ℕ) : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hc
      rw [hLS] at hc
      have e : (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) = (S.R : ℝ) * Lr' ^ S.mM := by
        push_cast; rw [← hLS]; rfl
      rw [e]; linarith) h10'
  obtain ⟨-, hFU, -⟩ := hFapp
  have hRW0 := (hFU U α₀ hα₀ hUold hbox).1 _ le_rfl
  have transport : ∀ {R R' : SeqDom} (e : R = R') (V : Config N (SequenceAverages.N0 R)),
      R.toDomSeq.RegWide G m₁ V (Cpf * α₀) Set.univ true →
      R'.toDomSeq.RegWide G m₁ (cast (congrArg (fun F => Config N (SequenceAverages.N0 F)) e) V) (Cpf * α₀)
        Set.univ true := by
    intro R R' e V hV; cases e; exact hV
  have hRW := transport (Lattices.SeqDom.truncate_full (retainedBaseReblock (oldSeq S n) m₁ hm₁M
    (retained_base_cells (S := oldSeq S n) hm₁M))) U hRW0
  have hcU : cast (congrArg (fun F => Config N (SequenceAverages.N0 F))
      (Lattices.SeqDom.truncate_full (retainedBaseReblock (oldSeq S n) m₁ hm₁M
        (retained_base_cells (S := oldSeq S n) hm₁M)))) U = U := cast_eq _ _
  rw [hcU] at hRW
  have hReg : (retainedBaseReblock (oldSeq S n) m₁ hm₁M (retained_base_cells (S := oldSeq S n) hm₁M)).toDomSeq.RegWide
      G m₁ U α' Set.univ := fun j hj c s hc hZ => by
    obtain ⟨u, A, h1, h2, h3, -⟩ := hRW j hj c s hc hZ
    exact ⟨u, A, h1, h2, h3, fun h' => by cases h'⟩
  -- the current
  have hJ := current_lieC_of_G hG (oldSeq S n) hGc hconn hU.1
  have hJγ : ∀ i x, vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖current (aC (oldSeq S n)) hG U i x‖ ≤ γJ :=
    retained_critical_reference_current_norm (S := oldSeq S n) hG U hUold hRM4
  -- the Landau side, the reality, the symmetry of `Δ^{(2)}`, the averages
  obtain ⟨-, -, -, hC, hQ1, -, -, -, hvert, hMin⟩ := hside (oldSeq S n) m₁ hm₁M hSL hM1S hRm hϱL h10' ΩD hWR hDR
    U α' γJ hα'0 hγJ0 hU.1 hReg hJ hJγ hsmB1
  obtain ⟨hTop, hrealH⟩ := hrealS (oldSeq S n) m₁ hm₁M hSL hM1S hRm hϱL h10' hm₃ h21R hnl ΩD hWR hDR U α' γJ
    hα'0 hγJ0 hU.1 hReg hJ hJγ hsmB2
  have hsymD := hsymS (oldSeq S n) m₁ hm₁M hSL h10' hm₄ h21R hnl ΩD hWR hDR U α' hα'0 hU.1 hReg hsm4a
  have hQr := hQrS (oldSeq S n) m₁ hm₁M hSL h10' hm₅ h21R hnl ΩD hWR hDR U α' hα'0 hU.1 hReg hsm5
  have hQg := hQgS (oldSeq S n) m₁ hm₁M hSL h10' hm₆ h21R hnl ΩD hWR hDR U α' hα'0 hU.1 hReg hsm6
  -- the minimiser `A = H₁μ`, `μ = embB B`
  set A := dirichletH1 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U) (embB S n B) with hAdef
  have hAlie : ∀ i x, A i x ∈ G.lie := (hrealH (embB S n B) (embB_mem_lie S n hB)).2
  have hQH : ∀ c, (Qseq (oldSeq S n) (fun _ => True) logM U A c)ᴴ = Qseq (oldSeq S n) (fun _ => True) logM U A c :=
    fun c => (hQr A hAlie c).1
  have hRH : ∀ x, (SFBounds.RsD (oldSeq S n) hG (fun _ => True) logM U 1 ((oldSeq S n).ef ⁻¹' ΩD)
      (Ds1L (aC (oldSeq S n)) U A) x)ᴴ = SFBounds.RsD (oldSeq S n) hG (fun _ => True) logM U 1
        ((oldSeq S n).ef ⁻¹' ΩD) (Ds1L (aC (oldSeq S n)) U A) x := by
    intro x
    have hz := RsD_H1_zero hG (oldSeq S n) ΩD U (current (aC (oldSeq S n)) hG U) hC rfl (embB S n B)
    have hx : SFBounds.RsD (oldSeq S n) hG (fun _ => True) logM U 1 ((oldSeq S n).ef ⁻¹' ΩD)
        (Ds1L (aC (oldSeq S n)) U A) x = 0 := by
      rw [hAdef]; exact congrFun hz x
    rw [hx]; simp
  have hQA := hQ1 (embB S n B) (fun c => GaugeGroup.lie_subset_lieC (embB_mem_lie S n hB c))
    (fun c hc => embB_supp S hn ΩD hΩD B c hc)
  -- the summation bounds
  have hRMr : ∀ {t : ℝ}, (R₀.toContSeq).r1 1 t ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ((oldSeq S n).toContSeq).r1 1 t ≤ (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) :=
    fun ht => by rw [r1_eq_of_L (S := oldSeq S n) hSL]; exact ht
  have hsumB : ∀ y : Bp (oldSeq S n), ∑ z : Bp (oldSeq S n), Real.exp (-(δ * dB (oldSeq S n) y z)) ≤ c₁ := by
    intro y
    have := sum_dB_le (oldSeq S n) hδ (hRMr ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hϱ)))) y
    rwa [c1_eq_of_L (S := oldSeq S n) hSL] at this
  have hsumV : ∀ y : Bp (oldSeq S n), ∑ z : Bp (oldSeq S n), Real.exp (-(δ' * dB (oldSeq S n) y z)) ≤ cV := by
    intro y
    have := sum_dB_le (oldSeq S n) hδ' (hRMr ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ))))) y
    rwa [c1_eq_of_L (S := oldSeq S n) hSL] at this
  have hRMpos : (0 : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : 0 < S.R * S.L ^ S.mM := by omega
    exact_mod_cast this
  have hlogRM : Real.log (oldSeq S n).L / (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) ≤ δ' / 4 := by
    have h4 : 4 * Real.log R₀.L / δ' ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ))))
    show Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ δ' / 4
    have hlog : Real.log (S.L : ℝ) = Real.log (R₀.L : ℝ) := by rw [hSL]
    rw [div_le_iff₀ hRMpos, hlog]
    rw [div_le_iff₀ hδ'] at h4
    linarith only [h4]
  have hsumW : ∀ q : Bp (oldSeq S n), ∑ y : Bp (oldSeq S n),
      Real.exp (-(δ' / 2 * dB (oldSeq S n) y q)) * aB (oldSeq S n) y ≤ cW * aB (oldSeq S n) q := by
    intro q
    have := sum_dB_weighted_le (oldSeq S n) hδ' hlogRM (hRMr ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ)))))) q
    rw [c1_eq_of_L (S := oldSeq S n) hSL] at this
    have e : ((oldSeq S n).L : ℝ) = Lr' := hLS
    rw [e] at this
    exact this
  -- `hΔ`: the terms `Δ'` and `Δ^{(2)}` in `ℓ²`
  have h1 := hessP_l2_le hG (oldSeq S n) U (ε := ((oldSeq S n).L : ℝ) ^ 2 * α₀) (by positivity)
    (hPl_of_regular hG (oldSeq S n) U hUold hα₀.le hRM4 hsN) (hAd_of_G (oldSeq S n) hU.1) A
    (fun i x => GaugeGroup.lie_subset_lieC (hAlie i x))
  have h2 := vertex_l2_le (oldSeq S n) (dirichletDelta2 (S := oldSeq S n) hG ΩD U (current (aC (oldSeq S n)) hG U))
    hsymD hB' hγJ0 hvert hδ'.le hsumV A
  have hLo : ((oldSeq S n).L : ℝ) = Lr' := hLS
  rw [hLo] at h1 h2
  have hΔ := hΔ_of_bounds (k₁ := k₁) (k₂ := k₂) (ε := α₀) (a := wnorm (oldSeq S n) A)
    (le_of_le_of_eq h1 (by rw [hk₁]; ring)) (le_of_le_of_eq h2 (by rw [hk₂, hγJ, hLS]; ring))
  -- `hcirc`
  have hcirc := hcircS S hhS hn hnl hRM4 ΩD hΩD U hα₀.le hU hαc hQg B A hB0 hQA hAlie
  -- `hpairs`
  have hQ' : ∀ c ∈ cO S n, Qt (RetainedGauge.averaged S U n) (up (hS S) S.mT S.k n c.2) c.1 (hS S) B = 0 := by
    intro c hc
    have := hQ c hc
    simp only [CoordSetting.Qt, hσ] at this
    exact this
  have hRegP' : RetainedRegionalRegularAverages.RegionalPlaqAveragesAt G (hS S) εP := by rw [hhS]; exact hRegP
  have hRegR' : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) εR := by rw [hhS]; exact hRegR
  obtain ⟨hGs, hpairs⟩ := hpairsS S hhS hRegP' hRegR' hU hα₀.le hαP hαR hRM4 hRM5 hn hn8 hΩ2 hαp B hB hB0 hQ'
  have hγK : γ' - K₄ * α₀ = 1 / (30 * (2 ^ 17 * ((2 * hS S + 1 : ℕ) : ℝ) ^ 16)) - 1024 * N * Cerr (hS S) / 30 *
      (Real.pi / 2 * (Real.sqrt N * (6 * hS S + 5) * (2 * α₀))) := by rw [hγ', hK₄, hhS]; ring
  rw [← hγK] at hpairs
  have hVq : RetainedGauge.averaged S U n = Vq (hS S) S.mT S.k U n := rfl
  have hpairs' : (γ' - K₄ * α₀) * ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (B b.1 b.2) ≤
      8 * (Pcirc S n (Vq (hS S) S.mT S.k U n) B / 2 + (G2 S n σ.Vref B).re) := by
    rw [hσ, ← hVq]; exact hpairs
  rw [← hσ] at hGs
  -- `hcur`
  have hcur := hcur_step hG S n hn ΩD U σ hh1S hmT1 hGc hr hLog hrM B hB hB0 hB' hγJ0 hcW0 hMin hJγ hsumW
  have hK₆e : 64 * N * B' * cW * (16 * Lr (hS S) ^ 3 / r0 (hS S) rM ^ 2) * γJ = K₆ * α₀ := by
    rw [hK₆, hγJ, hhS, hLS]; ring
  rw [hK₆e] at hcur
  -- the smallness conditions of the conclusion
  have hsq : α₀ ^ 2 ≤ α₀ := by nlinarith only [hα₀, hα1]
  have e1 : (N : ℝ) ^ 2 * (B₁ * c₁) * ((81 / 64) * K₃ * α₀ + Kc * α₀ ^ 2) ≤ Kall * α₀ := by
    rw [hKall]
    have hq : Kc * α₀ ^ 2 ≤ Kc * α₀ := mul_le_mul_of_nonneg_left hsq hKc
    have hN0 : 0 ≤ (N : ℝ) ^ 2 * (B₁ * c₁) := by positivity
    linarith only [mul_le_mul_of_nonneg_left hq hN0]
  have hs0 : (N : ℝ) ^ 2 * (B₁ * c₁) * ((81 / 64) * K₃ * α₀ + Kc * α₀ ^ 2) ≤ 1 / 2 := by
    have e2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Kall + 1)).1 (hα₀a.trans hA221)
    linarith only [e1, e2, hα₀]
  have hs : K₄ * α₀ / 16 + (N : ℝ) ^ 2 * (B₁ * c₁) * ((81 / 64) * K₃ * α₀ + Kc * α₀ ^ 2) / 2 + K₆ * α₀ ≤
      γ' / 32 := by
    have e2 := (le_div_iff₀ (by positivity : (0 : ℝ) < Ksum + 1)).1 (hα₀a.trans hA2221)
    have e3 : K₄ * α₀ / 16 + (N : ℝ) ^ 2 * (B₁ * c₁) * ((81 / 64) * K₃ * α₀ + Kc * α₀ ^ 2) / 2 + K₆ * α₀ ≤
        Ksum * α₀ := by rw [hKsum]; linarith only [e1]
    linarith only [e3, e2, hα₀]
  -- Stage B
  exact hstB S hn m₁ hm₁M hSL hM1S hRm hϱL h10' ΩD hWR hDR hΩD U α' γJ hα'0 hγJ0 hU.1 hReg hJ hJγ hsmA σ B hB
    hQH hRH hAlie hTop hc₁0 hsumB hα₀.le hKc hK₃0 hK₄0 hK₆0 hΔ hcirc hGs hpairs' hcur hs0 hs

open Classical in
/-- **`thm:unit-lattice`(i), Positivity**: there are `M₁, R₁, ϱ` (the setting's constants) and `γ₀ > 0`, `a₉ > 0`,
depending on `L`, `G` and `r_M` only, such that in the setting of a step (`M ≥ M₁`, `RM ≥ 6LR₁M₁`, `RM ≥ ϱ`,
`Ω_{n+2} = ∅`, a wide Dirichlet domain of cells containing the `3a_{n+1}`-neighbourhood of
`Ω_{n+1}`), for data regular with a constant `α₀ > 0` with `Mα₀ ≤ a₉` and the coordinate setting `σ` of the step
(`𝖼' = 𝖼(𝒪)`, `𝖻' = 𝖻(𝒪)`, real, `V^{(n)} = M^n(U)`), `re⟨CB̃, Δ^{(n)}CB̃⟩ ≥ γ₀Σ_{b ∈ 𝖻^*(𝒪)}|B̃(b)|²` for the
functions `B̃` with values in `𝔤`. -/
theorem unit_lattice_i_final (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    {rM : ℝ} (hrM : 0 < rM) :
    ∃ (M₁ R₁ : ℕ) (ϱ γ₀ a₉ : ℝ), 0 < γ₀ ∧ 0 < a₉ ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → S.Ω (n + 2) = ∅ →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 0) c) →
      (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RetainedGauge.RegularField S hG U α₀ →
      ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a₉ →
    ∀ {r : ℝ}, 0 < r →
      (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
        (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) →
      rM ≤ r / (16 * Lr (hS S)) →
    ∀ (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = RetainedGauge.averaged S U n →
      (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) → (∀ b, b ∈ σ.bset ↔ b ∈ bO S n) → σ.IsReal →
    ∀ (Bt : Form1 N (nn (hS S) S.mT S.k n)), (∀ μ x, Bt μ x ∈ G.lie) →
      γ₀ * ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (Bt b.1 b.2) ≤
        (unitForm hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ (σ.Cmap Bt)).re := by
  obtain ⟨M₁, R₁, ϱ, γ₁, a₉, hγ₁, ha₉, hbg⟩ := unit_lattice_i_bg hG hGc hconn hN R₀ hrM
  refine ⟨M₁, R₁, ϱ, γ₁, a₉, hγ₁, ha₉, ?_⟩
  intro S n hSL hn hMM hRM6 hϱ hΩ2 ΩD hW hcells hΩD U α₀ hα₀ hU hMα r hr hLog hrMG σ hσ hcs hbs hreal Bt hBt
  have hh : 1 ≤ hS S := by have := S.three_le_L; have := SequenceAverages.L_eq S; omega
  have hm : 1 ≤ S.mT := S.one_le_mT
  set CB := σ.Cmap Bt with hCB
  have hCg : ∀ μ x, CB μ x ∈ G.lie := Cmap_mem_lie σ hh hm hn hG hGc hreal hLog hrM hrMG hBt
  have hC0 : ∀ ν z, (ν, z) ∉ bO S n → CB ν z = 0 := fun ν z hz =>
    Cmap_zero_off σ Bt (fun h' => hz ((hbs _).1 h'))
  have hCQ : ∀ c ∈ cO S n, σ.Qt CB c = 0 := fun c hc => by
    have := LQt_Cmap σ hh hm hn hrM Bt ((hcs c).2 hc)
    rcases smul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (Nat.cast_ne_zero.2 (by omega))
    · exact h0
  have hmain := hbg S n hSL hn hMM hRM6 hϱ hΩ2 ΩD hW hcells hΩD U α₀ hα₀ hU hMα hr hLog σ hσ CB hCg hC0 hCQ
  refine le_trans ?_ hmain
  refine mul_le_mul_of_nonneg_left ?_ hγ₁.le
  calc ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (Bt b.1 b.2)
      = ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (CB b.1 b.2) := by
        refine Finset.sum_congr rfl fun b hb => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        have := congrFun (congrFun (restrictStar_Cmap σ Bt) b.1) b.2
        simp only [CoordSetting.restrictStar, if_pos hb] at this
        rw [← hCB] at this; rw [this]
    _ ≤ ∑ b ∈ Finset.univ.filter (· ∈ bO S n), hs2 (CB b.1 b.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
          exact (hbs b).1 hb.1) fun _ _ _ => hs2_nonneg _

end RetainedUnit
end CoreLean
