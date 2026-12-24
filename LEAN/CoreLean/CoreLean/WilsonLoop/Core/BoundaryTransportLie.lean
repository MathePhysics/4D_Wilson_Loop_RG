module

public import CoreLean.P3B29b
public import CoreLean.RetainedHaarDensity
public import CoreLean.CubeRepCharts
public import CoreLean.WilsonLoop.Core.BoundaryTransportField

@[expose] public section

/-!
# The boundary field along a move has its values in `𝔤ᶜ`

`lem:boundary-transport` (Core, `BALABAN_CORE.tex`): for `A`, `𝐇` with values in `𝔤ᶜ` and `h ∈ 𝔤ᶜ` the matrix
`𝒯_𝐇(h)` lies in `𝔤ᶜ`, so that `𝒯_𝐇h` is a boundary field in the sense of `def:other-terms`(ii).

* `mem_lieC_of_line`: a function of one complex variable with values in `𝔤` at the real points has its value at `i` in `𝔤ᶜ`.
* `exists_averaged_real`: the averages of `e^{iA}U₀` lie in `G` for `A` with values in `𝔤`.
* `fieldTransport_eq_psi`: `𝒯_𝐇(h) = Ψ(𝒯_𝐇(0), Ad_{u₋}⁻¹h)`.
* `exists_fieldTransport_mem`: `𝒯_𝐇(h) ∈ 𝔤ᶜ`: at real `A`, `𝐇` the number `𝒯_𝐇(0)` is the logarithm of an element of `G`
  near the identity, and the complex line through the real and the imaginary parts gives the general case.
-/

open scoped Matrix.Norms.L2Operator Topology
open NormedSpace

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge RetainedUnit AverageHolo PairConcrete RetainedAdmissiblePair WalkLocal

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- **Values in `𝔤ᶜ` along a complex line**: a holomorphic function on the disc of the radius `2` with values in `𝔤` at the
real points has its value at `i` in `𝔤ᶜ`. -/
theorem mem_lieC_of_line [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {g : ℂ → Mat}
    (hd : DifferentiableOn ℂ g (Metric.ball 0 2)) (hr : ∀ s : ℝ, |s| < 1 → g s ∈ G.lie) : g Complex.I ∈ G.lieC := by
  set f : ℂ → Mat := fun t => g t - piL hG (g t) with hf
  have hfd : DifferentiableOn ℂ f (Metric.ball 0 2) := hd.sub ((piL hG).differentiable.comp_differentiableOn hd)
  have hzero : ∀ s : ℝ, |s| < 1 → f s = 0 := fun s hs => by
    show g s - piL hG (g s) = 0
    rw [show piL hG (g s) = g s from piProj_self hG (GaugeGroup.lie_subset_lieC (hr s hs)), sub_self]
  have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℂ), f t = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
    set s : ℝ := min (ε / 2) (1 / 2)
    have hs0 : 0 < s := lt_min (by positivity) (by norm_num)
    refine ⟨(s : ℂ), hεU ⟨?_, ?_⟩, hzero s ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_eq_zero]; exact hs0.ne'
    · rw [abs_of_pos hs0]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h0 := (hfd.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball 0 2).isPreconnected (Metric.mem_ball_self (by norm_num)) hfreq
  have hI : f Complex.I = 0 := h0 (by rw [mem_ball_zero_iff, Complex.norm_I]; norm_num)
  rw [sub_eq_zero.1 hI]
  exact proj_mem hG _

/-- **The averages of `e^{iA}U₀` for a real form** lie in `G` (`levels_real_moved`), at a bond whose two blocks lie in a set
on which the plaquettes of `U₀` and the form are small. -/
theorem exists_averaged_real [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → 2 ≤ S.mT → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U₀ : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U₀ →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ c →
      (∀ μ ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ + unit _ ν ∈ Q →
        hs (((plaq U₀ μ ν x : GLN) : Mat) - 1) ≤ α * (((S.L : ℝ) ^ 2)⁻¹) ^ n) →
      (∀ μ x, A μ x ∈ G.lie) → (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → (S.L : ℝ) ^ n * ‖A μ x‖ ≤ c) →
      ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q → blockN S n (y + unit _ μ) ⊆ Q →
        averaged S (moveC U₀ A) n μ y ∈ G.carrier := by
  classical
  obtain ⟨c, hc, hR⟩ := CoreLean.RetainedRegionalRegularAverages.levels_real_moved G hGc h hh
  refine ⟨c / 2, by positivity, ?_⟩
  intro S hSh hmT n hn Q U₀ hU₀ A α hα hαc hP hAl hA μ y hy hy'
  subst hSh
  have hLr : (((2 * hS S + 1 : ℕ) : ℝ)) = (S.L : ℝ) := by rw [← L_eq S]
  have hLpos : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.Lpos) n
  have hQ : ∀ x, Rg (hS S) n μ 0 x →
      img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x ∈ Q :=
    fun x hx => img_mem_of_blocks S hn hy hy' hx
  set X : Form1 N (SequenceAverages.N0 S) := fun ρ z => if z ∈ Q ∧ z + unit _ ρ ∈ Q then A ρ z else 0 with hX
  have hb := (hR S.mT S.k n μ hn (RetainedSmallField.level_size_all S hmT) (cOf (hS S) S.mT S.k y) U₀ X A α c hU₀ hα hc
    (hαc.trans (half_le_self hc.le)) le_rfl ?_ ?_ ?_ ?_).1 n le_rfl μ 0 (rb_top (hS S) n μ).1 (rb_top (hS S) n μ).2.1
      (rb_top (hS S) n μ).2.2
  · simp only [img_zero', baseOf_top] at hb
    exact hb
  · intro μ' ν' x _ h0 h1 h2 h3
    have e1 := img_add_single' S y x μ'
    have e2 := img_add_single' S y x ν'
    have e3 : img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0
        (x + Pi.single μ' 1 + Pi.single ν' 1) =
        img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x +
          unit _ μ' + unit _ ν' := by
      rw [img_add_single', img_add_single']
    have hp := hP μ' ν' _ (hQ x h0) (e1 ▸ hQ _ h1) (e2 ▸ hQ _ h2) (e3 ▸ hQ _ h3)
    rw [hLr]
    exact hp
  · intro ρ z
    simp only [hX]
    split_ifs
    · exact hAl ρ z
    · exact G.zero_mem_lie
  · rw [hLr, ← div_eq_mul_inv]
    refine (pi_norm_lt_iff (by positivity)).2 fun ρ => (pi_norm_lt_iff (by positivity)).2 fun z => ?_
    simp only [hX]
    split_ifs with hz
    · rw [lt_div_iff₀ hLpos, mul_comm]
      exact (hA ρ z hz.1 hz.2).trans_lt (half_lt_self hc)
    · rw [norm_zero]; positivity
  · intro ρ x _ h0 h1
    have h2 := hQ _ h1
    rw [img_add_single] at h2
    simp only [hX]
    exact (ite_eq_left ⟨hQ _ h0, h2⟩).symm

/-- The exponential of the transported field is the product in `eq:boundary-transport`. -/
theorem exp_I_boundaryTransport {m' m um up : GLN} {h : Mat}
    (hn : ‖((m' * up⁻¹ * m⁻¹ * expU (Complex.I • h) * um : GLN) : Mat) - 1‖ < 1) :
    exp (Complex.I • boundaryTransport m' m um up h) = ((m' * up⁻¹ * m⁻¹ * expU (Complex.I • h) * um : GLN) : Mat) := by
  unfold boundaryTransport
  rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  exact exp_LogM hn

/-- `𝒯_𝐇(h) = Ψ(𝒯_𝐇(0), Ad_{u₋}⁻¹h)`. -/
theorem boundaryTransport_eq_psi {m' m um up : GLN} {h : Mat} (hn : ‖((m' * up⁻¹ * m⁻¹ * um : GLN) : Mat) - 1‖ < 1) :
    boundaryTransport m' m um up h = psi (boundaryTransport m' m um up 0) (Ad um⁻¹ h) := by
  have e0 : m' * up⁻¹ * m⁻¹ * expU (Complex.I • (0 : Mat)) * um = m' * up⁻¹ * m⁻¹ * um := by
    rw [smul_zero, show expU (0 : Mat) = 1 from Units.ext (by rw [expU_val, exp_zero, Units.val_one]), mul_one]
  have e1 : exp (Complex.I • boundaryTransport m' m um up 0) = ((m' * up⁻¹ * m⁻¹ * um : GLN) : Mat) := by
    unfold boundaryTransport
    rw [e0, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    exact exp_LogM hn
  have e2 : exp (Complex.I • Ad um⁻¹ h) = ((um⁻¹ * expU (Complex.I • h) * um : GLN) : Mat) := by
    rw [← Ad_smul, ← expU_val, expU_Ad, inv_inv]
  rw [psi_eq_Log, e1, e2, ← Units.val_mul, Complex.inv_I]
  unfold boundaryTransport
  congr 3
  group

/-- The scale of the sizes on the two blocks of a bond: `Lⁿ‖a₀E‖ ≤ c` there. -/
theorem BondBlocks.scaled_le {S : SeqDom} {n : ℕ} {p₁ p₂ : BPt S} {μ : Fin 4} {y : Level[S, n]}
    (hb : BondBlocks S n p₁ p₂ μ y) {E : Forms[S]} {c : ℝ} (hE : ∀ ρ x, vectorBlockSpacing S x * ‖E ρ x‖ ≤ c) (ρ : Fin 4)
    {x : Fine[S]} (hx : x ∈ twoBlocks S p₁ p₂) :
    sp S.L S.k (n + 1) * ‖E ρ x‖ ≤ c ∧ (S.L : ℝ) ^ n * ‖(aC S • E) ρ x‖ ≤ c := by
  have hv : vectorBlockSpacing S x = sp S.L S.k (n + 1) := by
    rcases hx with hx | hx
    · rw [determiningBlock_local_spacing S p₁ x hx, hb.order₁]
    · rw [determiningBlock_local_spacing S p₂ x hx, hb.order₂]
  have h1 : sp S.L S.k (n + 1) * ‖E ρ x‖ ≤ c := hv ▸ hE ρ x
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 : 0 < a0 S := a0_pos S
  have hsp : sp S.L S.k (n + 1) = (S.L : ℝ) ^ (n + 1) * a0 S := by simp [sp, a0]
  have e : ‖(aC S • E) ρ x‖ = a0 S * ‖E ρ x‖ := by
    show ‖aC S • E ρ x‖ = _
    rw [norm_smul]
    congr 1
    simp [aC, abs_of_pos ha0]
  refine ⟨h1, ?_⟩
  rw [e, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans h1
  rw [hsp]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.le_succ n)) ha0.le

/-- The plaquettes of `U₀` on the two blocks of a bond. -/
theorem SmallMove.plaq_blocks {G : GaugeGroup N} {S : SeqDom} {c : ℝ} {U₀ : Cfg[S]} {A H : Forms[S]} {α : ℝ}
    (hsm : SmallMove G S c U₀ A H α) {n : ℕ} {p₁ p₂ : BPt S} {μ : Fin 4} {y : Level[S, n]}
    (hb : BondBlocks S n p₁ p₂ μ y) (ρ ν : Fin 4) (x : Fine[S]) (h0 : x ∈ twoBlocks S p₁ p₂)
    (h1 : x + unit _ ρ ∈ twoBlocks S p₁ p₂) (h2 : x + unit _ ν ∈ twoBlocks S p₁ p₂)
    (h3 : x + unit _ ρ + unit _ ν ∈ twoBlocks S p₁ p₂) :
    hs (((CoreLean.plaq U₀ ρ ν x : GLN) : Mat) - 1) ≤ α * (((S.L : ℝ) ^ 2)⁻¹) ^ n := by
  have hα := hsm.nonneg
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 : 0 < a0 S := a0_pos S
  have hsp : sp S.L S.k (n + 1) = (S.L : ℝ) ^ (n + 1) * a0 S := by simp [sp, a0]
  have hQΩ : ∀ x ∈ twoBlocks S p₁ p₂, S.ef x ∈ S.Ω (n + 1) := by
    rintro x (hx | hx)
    · exact hb.order₁ ▸ RetainedSmallField.Δy_subset_Ω_of_det S p₁ hx
    · exact hb.order₂ ▸ RetainedSmallField.Δy_subset_Ω_of_det S p₂ hx
  by_cases hρν : ρ = ν
  · subst hρν
    rw [LatticePaths.plaq_self, Units.val_one, sub_self, show CoreLean.hs (0 : Mat) = 0 from SupportCont.hs_zero]
    positivity
  · refine (hsm.plaq (n + 1) hb.le ρ ν x hρν ⟨hQΩ _ h0, hQΩ _ h1, hQΩ _ h2, hQΩ _ h3⟩).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hα
    have e : a0 S / sp S.L S.k (n + 1) = ((S.L : ℝ) ^ (n + 1))⁻¹ := by
      rw [hsp, mul_comm, div_mul_eq_div_div, div_self ha0.ne', one_div]
    rw [e, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 (by omega))

theorem SmallMove.alpha_le {G : GaugeGroup N} {S : SeqDom} {c : ℝ} {U₀ : Cfg[S]} {A H : Forms[S]} {α : ℝ}
    (hs : SmallMove G S c U₀ A H α) : α ≤ c :=
  (le_mul_of_one_le_left hs.nonneg (one_le_pow₀ (by exact_mod_cast S.Lpos))).trans hs.le

theorem SmallMove.mono {G : GaugeGroup N} {S : SeqDom} {c c' : ℝ} (hc : c ≤ c') {U₀ : Cfg[S]} {A H : Forms[S]} {α : ℝ}
    (hs : SmallMove G S c U₀ A H α) : SmallMove G S c' U₀ A H α :=
  ⟨hs.nonneg, hs.le.trans hc, hs.gauge, hs.plaq, hs.mem, fun μ x => ⟨(hs.size μ x).1.trans hc, (hs.size μ x).2.trans hc⟩⟩

/-- **The boundary field along a move lies in `𝔤ᶜ`**, and in `𝔤` for real forms (`lem:boundary-transport`). -/
theorem exists_fieldTransport_mem [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → 11 ≤ S.L → 2 ≤ S.mT →
      2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      ∀ (U₀ : Cfg[S]) (A H : Forms[S]) (α : ℝ), SmallMove G S c U₀ A H α →
      ∀ (n : ℕ) (p₁ p₂ : BPt S) (μ : Fin 4) (y : Level[S, n]), BondBlocks S n p₁ p₂ μ y →
      ∀ b ∈ G.lieC, ‖b‖ ≤ 1 / 16 → fieldTransport S U₀ A H n μ y b ∈ G.lieC ∧
        ((∀ ρ x, A ρ x ∈ G.lie) → (∀ ρ x, H ρ x ∈ G.lie) → b ∈ G.lie → fieldTransport S U₀ A H n μ y b ∈ G.lie) := by
  have hG := GaugeGroup.lieInput_of_isClosed hGc
  obtain ⟨c₀, C, c₄, C₁, C₂, hc₀, hC, hT⟩ := exists_fieldTransport G hGc h hh
  obtain ⟨c₁, hc₁, hReal⟩ := exists_averaged_real G hGc h hh
  obtain ⟨c₄', c₄'', cSmall, C₁', C₂', -, -, hcS, -, -, -, -, -, hPair⟩ := retained_admissible_pair G hGc h hh
  obtain ⟨r, hr, hr4, hLog⟩ := log_mem_lie G hGc
  -- the number
  obtain ⟨c, hc, k1, k2, k3, k4, k5, k6⟩ : ∃ c : ℝ, 0 < c ∧ 3 * c ≤ c₀ ∧ 30 * c ≤ c₁ ∧ 12 * c ≤ cSmall ∧ 192 * c ≤ 1 ∧
      6 * (C * c) ≤ r ∧ 3072 * (C * c) ≤ 1 := by
    set K := 3 / c₀ + 30 / c₁ + 12 / cSmall + 192 + 6 * C / r + 3072 * C with hK
    have p1 : 0 < 3 / c₀ := by positivity
    have p2 : 0 < 30 / c₁ := by positivity
    have p3 : 0 < 12 / cSmall := by positivity
    have p4 : 0 < 6 * C / r := by positivity
    have p5 : 0 < 3072 * C := by positivity
    have hK0 : 0 < K := by positivity
    have key : ∀ a : ℝ, a ≤ K → a * (1 / K) ≤ 1 := fun a ha => by
      rw [mul_one_div]; exact (div_le_one hK0).2 ha
    have q : ∀ a d : ℝ, 0 < d → a / d ≤ K → a * (1 / K) ≤ d := fun a d hd ha => by
      have h1 := mul_le_mul_of_nonneg_right (key _ ha) hd.le
      rw [one_mul] at h1
      calc a * (1 / K) = a / d * (1 / K) * d := by field_simp
        _ ≤ d := h1
    refine ⟨1 / K, by positivity, q 3 c₀ hc₀ ?_, q 30 c₁ hc₁ ?_, q 12 cSmall hcS ?_, key 192 ?_, ?_, ?_⟩
    · linarith only [hK, p2, p3, p4, p5]
    · linarith only [hK, p1, p3, p4, p5]
    · linarith only [hK, p1, p2, p4, p5]
    · linarith only [hK, p1, p2, p3, p4, p5]
    · rw [← mul_assoc]; exact q (6 * C) r hr (by linarith only [hK, p1, p2, p3, p5])
    · rw [← mul_assoc]; exact key _ (by linarith only [hK, p1, p2, p3, p4])
  refine ⟨c, hc, ?_⟩
  intro S hSh hL hmT hRM U₀ A H α hs n p₁ p₂ μ y hB
  have hn : n ≤ S.k := (Nat.le_succ n).trans hB.le
  have hbl : blockN S n y ⊆ twoBlocks S p₁ p₂ := fun x hx => Or.inl (hB.subset₁ x hx)
  have hbl' : blockN S n (y + unit _ μ) ⊆ twoBlocks S p₁ p₂ := fun x hx => Or.inr (hB.subset₂ x hx)
  have ha0 : 0 < a0 S := a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  -- the statement of part (i) with the number `3c`
  have hField : ∀ A H : Forms[S], SmallMove G S (3 * c) U₀ A H α → _ := fun A H h3 =>
    ((hT S hSh hL hRM U₀ A H α (h3.mono k1)).2 n p₁ p₂ μ y hB (3 * c) (by positivity) k1 fun ρ x hx _ =>
      (hB.scaled_le (fun ρ x => (h3.size ρ x).2) ρ hx).1)
  -- the real points
  have hre : ∀ A H : Forms[S], SmallMove G S (3 * c) U₀ A H α → (∀ ρ x, A ρ x ∈ G.lie) → (∀ ρ x, H ρ x ∈ G.lie) →
      fieldTransport S U₀ A H n μ y 0 ∈ G.lie := by
    intro A H h3 hA hH
    obtain ⟨-, h4⟩ := hField A H h3
    obtain ⟨h5, h6, -⟩ := h4 0 (by rw [norm_zero]; norm_num)
    have hP := (hT S hSh hL hRM U₀ A H α (h3.mono k1)).1
    have hglob : ∀ E : Forms[S], (∀ ρ x, vectorBlockSpacing S x * ‖E ρ x‖ ≤ 3 * c) → ∀ ρ x, ‖(aC S • E) ρ x‖ ≤ 1 / 64 := by
      intro E hE ρ x
      have e : ‖(aC S • E) ρ x‖ = a0 S * ‖E ρ x‖ := by
        show ‖aC S • E ρ x‖ = _
        rw [norm_smul]
        congr 1
        simp [aC, abs_of_pos ha0]
      rw [e]
      refine ((mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hE ρ x)).trans (by linarith only [k4])
      exact le_mul_of_one_le_right ha0.le (one_le_pow₀ hL1)
    have gA := hglob A fun ρ x => (h3.size ρ x).1
    have gH := hglob H fun ρ x => (h3.size ρ x).2
    have rl : ∀ E : Forms[S], (∀ ρ x, E ρ x ∈ G.lie) → ∀ ρ x, (aC S • E) ρ x ∈ G.lie := fun E hE ρ x =>
      G.smul_mem_lie (hE ρ x) (a0 S)
    have hsum : ∀ ρ x, ‖(aC S • H) ρ x‖ + ‖(aC S • A) ρ x‖ < Real.log 2 := fun ρ x => by
      have h1 := Real.log_two_gt_d9
      linarith only [gA ρ x, gH ρ x, h1]
    have hα := h3.alpha_le
    have sA := fun ρ x (hx : x ∈ twoBlocks S p₁ p₂) => (hB.scaled_le (fun ρ x => (h3.size ρ x).1) ρ hx).2
    have sH := fun ρ x (hx : x ∈ twoBlocks S p₁ p₂) => (hB.scaled_le (fun ρ x => (h3.size ρ x).2) ρ hx).2
    have m1 := hReal S hSh hmT n hn _ U₀ h3.gauge (aC S • A) α h3.nonneg (by linarith only [hα, k2, hc])
      (h3.plaq_blocks hB) (rl A hA) (fun ρ x hx _ => (sA ρ x hx).trans (by linarith only [k2, hc])) μ y hbl hbl'
    have m2 : averaged S (moveC (moveC U₀ (aC S • A)) (aC S • H)) n μ y ∈ G.carrier := by
      rw [moveC_moveC U₀ _ _ hsum]
      refine hReal S hSh hmT n hn _ U₀ h3.gauge _ α h3.nonneg (by linarith only [hα, k2, hc]) (h3.plaq_blocks hB)
        (fun ρ x => RetainedUnit.psi_mem_lie_ball hGc (rl H hH ρ x) (rl A hA ρ x) (hsum ρ x)) (fun ρ x hx _ => ?_)
        μ y hbl hbl'
      have h1 := CubeSmallField.norm_psi_le9 (X' := (aC S • H) ρ x) (Y' := (aC S • A) ρ x) (by linarith only [gH ρ x])
        (by linarith only [gA ρ x])
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (S.L : ℝ) ^ n)
      linarith only [h2, sA ρ x hx, sH ρ x hx, k2]
    have e0 : expU (Complex.I • (0 : Mat)) = 1 := by
      rw [smul_zero]; exact Units.ext (by rw [expU_val, exp_zero, Units.val_one])
    have hmem : averaged S (moveC (moveC U₀ (aC S • A)) (aC S • H)) n μ y *
        (pairTransformation S U₀ A H (SFCov.ups (hS S) S.mT S.k n (y + unit _ μ)))⁻¹ *
        (averaged S (moveC U₀ (aC S • A)) n μ y)⁻¹ * expU (Complex.I • (0 : Mat)) *
        pairTransformation S U₀ A H (SFCov.ups (hS S) S.mT S.k n y) ∈ G.carrier := by
      rw [e0, mul_one]
      exact G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.mul_mem m2 (G.carrier.inv_mem (hP.real hA hH _)))
        (G.carrier.inv_mem m1)) (hP.real hA hH _)
    have hexp := exp_I_boundaryTransport (h5.trans_lt (by norm_num))
    rw [sub_zero] at h6
    have h7 := RetainedSmallField.norm_exp_sub_one_le_two (x := Complex.I • fieldTransport S U₀ A H n μ y 0)
      (by rw [norm_I_smul']; linarith only [h6, k6])
    rw [norm_I_smul'] at h7
    unfold fieldTransport at h7 h6
    rw [hexp] at h7
    have h8 := (hLog _ hmem r (h7.trans (by linarith only [h6, k5])) le_rfl).1
    rw [one_div, Complex.inv_I] at h8
    exact h8
  -- the general point, on the line through the real and the imaginary parts
  have h0 : fieldTransport S U₀ A H n μ y 0 ∈ G.lieC := by
    choose A₁ hA₁ A₂ hA₂ eA nA₁ nA₂ using fun ρ x => lieC_parts (hs.mem ρ x).1
    choose H₁ hH₁ H₂ hH₂ eH nH₁ nH₂ using fun ρ x => lieC_parts (hs.mem ρ x).2
    let pA : ℂ → Forms[S] := fun t => (A₁ : Forms[S]) + t • (A₂ : Forms[S])
    let pH : ℂ → Forms[S] := fun t => (H₁ : Forms[S]) + t • (H₂ : Forms[S])
    have hsize : ∀ (E E₁ E₂ : Mat) (t : ℂ) (v : ℝ), 0 < v → ‖t‖ ≤ 2 → ‖E₁‖ ≤ ‖E‖ → ‖E₂‖ ≤ ‖E‖ → v * ‖E‖ ≤ c →
        v * ‖E₁ + t • E₂‖ ≤ 3 * c := fun E E₁ E₂ t v hv ht h1 h2 h3 => by
      have h4 : ‖E₁ + t • E₂‖ ≤ 3 * ‖E‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul]
        have := mul_le_mul ht h2 (norm_nonneg _) (by norm_num)
        linarith only [this, h1]
      have h5 := mul_le_mul_of_nonneg_left h4 hv.le
      linarith only [h5, h3]
    have hline : ∀ t : ℂ, ‖t‖ ≤ 2 → SmallMove G S (3 * c) U₀ (pA t) (pH t) α := fun t ht =>
      ⟨hs.nonneg, hs.le.trans (by linarith only [hc]), hs.gauge, hs.plaq, fun ρ x =>
        ⟨(GaugeGroup.lieCSubmodule hG).add_mem (GaugeGroup.lie_subset_lieC (hA₁ ρ x))
            ((GaugeGroup.lieCSubmodule hG).smul_mem t (GaugeGroup.lie_subset_lieC (hA₂ ρ x))),
          (GaugeGroup.lieCSubmodule hG).add_mem (GaugeGroup.lie_subset_lieC (hH₁ ρ x))
            ((GaugeGroup.lieCSubmodule hG).smul_mem t (GaugeGroup.lie_subset_lieC (hH₂ ρ x)))⟩, fun ρ x =>
        ⟨hsize _ _ _ t _ (vectorBlockSpacing_pos S x) ht (nA₁ ρ x) (nA₂ ρ x) (hs.size ρ x).1,
          hsize _ _ _ t _ (vectorBlockSpacing_pos S x) ht (nH₁ ρ x) (nH₂ ρ x) (hs.size ρ x).2⟩⟩
    have hd : DifferentiableOn ℂ (fun t : ℂ => fieldTransport S U₀ (pA t) (pH t) n μ y 0) (Metric.ball 0 2) := by
      intro t ht
      obtain ⟨-, h4⟩ := hField _ _ (hline t (mem_ball_zero_iff.1 ht).le)
      obtain ⟨-, -, h6⟩ := h4 0 (by rw [norm_zero]; norm_num)
      have hp : DifferentiableAt ℂ (fun t : ℂ => (pA t, pH t, (0 : Mat))) t :=
        ((differentiableAt_const _).add (differentiableAt_id.smul_const _)).prodMk
          (((differentiableAt_const _).add (differentiableAt_id.smul_const _)).prodMk (differentiableAt_const _))
      exact (h6.differentiableAt.comp (f := fun t : ℂ => (pA t, pH t, (0 : Mat))) t hp).differentiableWithinAt
    have h1 := mem_lieC_of_line hG hd fun s hs1 => hre _ _ (hline s (by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hs1]))
      (fun ρ x => GaugeGroup.add_mem_lie hGc (hA₁ ρ x) (G.smul_mem_lie (hA₂ ρ x) s))
      (fun ρ x => GaugeGroup.add_mem_lie hGc (hH₁ ρ x) (G.smul_mem_lie (hH₂ ρ x) s))
    have e1 : pA Complex.I = A := by funext ρ x; exact (eA ρ x).symm
    have e2 : pH Complex.I = H := by funext ρ x; exact (eH ρ x).symm
    simpa only [e1, e2] using h1
  -- the boundary field
  intro b hb hbn
  have h3 := hs.mono (c' := 3 * c) (by linarith only [hc])
  obtain ⟨hu, h4⟩ := hField A H h3
  obtain ⟨h5, h6, -⟩ := h4 0 (by rw [norm_zero]; norm_num)
  have e0 : expU (Complex.I • (0 : Mat)) = 1 := by
    rw [smul_zero]; exact Units.ext (by rw [expU_val, exp_zero, Units.val_one])
  rw [e0, mul_one] at h5
  have hpsi := boundaryTransport_eq_psi (h := b) (h5.trans_lt (by norm_num))
  have hx := hbl (ups_mem_blockN S hn y)
  obtain ⟨hu1, hu2⟩ := hu _ hx
  set u := pairTransformation S U₀ A H (SFCov.ups (hS S) S.mT S.k n y) with hudef
  have hcomp : u ∈ G.complexified := (hPair S hSh hL hRM U₀ A H α hs.nonneg (hs.le.trans (by linarith only [k3, hc]))
    hs.gauge hs.plaq hs.mem fun ρ x => ⟨(hs.size ρ x).1.trans (by linarith only [k3, hc]),
      (hs.size ρ x).2.trans (by linarith only [k3, hc])⟩).2 _
  have hAd : Ad u⁻¹ b ∈ G.lieC := GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer
    (GaugeGroup.complexified_le_lieCStabilizer hG (G.complexified.inv_mem hcomp)) hb
  have hnear : ∀ W : Mat, ‖W - 1‖ ≤ C * (3 * c) → ‖W‖ ≤ 1025 / 1024 := fun W hW => by
    calc ‖W‖ = ‖(W - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖W - 1‖ + ‖(1 : Mat)‖ := norm_add_le _ _
      _ ≤ 1025 / 1024 := by rw [norm_one]; linarith only [hW, k6]
  have hAdn : ‖Ad u⁻¹ b‖ ≤ 1 / 15 := by
    have h7 := GroupMean.norm_Ad_le u⁻¹ b
    rw [inv_inv] at h7
    refine h7.trans ?_
    calc _ ≤ 1025 / 1024 * (1 / 16) * (1025 / 1024) := mul_le_mul (mul_le_mul (hnear _ hu2) hbn (norm_nonneg _)
          (by norm_num)) (hnear _ hu1) (norm_nonneg _) (by norm_num)
      _ ≤ 1 / 15 := by norm_num
  have h9 : fieldTransport S U₀ A H n μ y b = psi (fieldTransport S U₀ A H n μ y 0) (Ad u⁻¹ b) := hpsi
  rw [h9]
  rw [sub_zero] at h6
  refine ⟨psi_mem hG h0 hAd (by linarith only [h6, k6, hAdn]), fun hA hH hbr => ?_⟩
  have hur : u ∈ G.carrier := (hT S hSh hL hRM U₀ A H α (h3.mono k1)).1.real hA hH _
  have h10 := Real.log_two_gt_d9
  exact RetainedUnit.psi_mem_lie_ball hGc (hre A H h3 hA hH) (G.Ad_mem_lie (G.carrier.inv_mem hur) hbr)
    (by linarith only [h6, k6, hAdn, h10])

end CoreLean.WilsonLoop

end
