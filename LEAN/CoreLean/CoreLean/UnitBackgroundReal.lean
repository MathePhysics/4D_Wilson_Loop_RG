module

public import CoreLean.SupW23
public import CoreLean.US8b
public import CoreLean.LAIVReal

@[expose] public section

/-! # The bilinear form of the unit lattice at the background is real and symmetric

BALABAN_CORE.tex, `def:unit-form`(iii) and `def:unit-walks`(iii): at a regular gauge field `U` with its current
`J = J(U)`, `⟨X, Δ^{(n)}Y⟩` is real and symmetric for functions `X`, `Y` on the bonds with values in `𝔤` which vanish off
`𝖻(𝒪)`. The operators `(QG₁Q^*)^{-1}` and `H₁` preserve `𝔤` (`reality_side_reblock`), `G₁` is symmetric
(`landau_side_reblock`), `C̃^{(2)}` is a symmetric form with values in `𝔤` (`Ct2bil_mem_lie`), and `𝐆^{(2)}` is a sum of
`tr B̄X B̄Y` with `B̄` with values in `𝔤` (`Btil_real_step`). The constants are chosen as in `unit_lattice_i_bg`. -/

open scoped Matrix.Norms.L2Operator Matrix
open Filter Topology

namespace CoreLean

namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Lattices SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete WalkLocal CompressedInverse
  MultiscaleAverages

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Second

variable {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)

include hG hh hm hj

/-- **`C̃^{(2)}(B)(c) ∈ 𝔤`** for `B` with values in `𝔤`, in a real setting. -/
lemma Ct2_mem_lie (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) {B : Form1 N (nn h m k j)} (hB : ∀ ν z, B ν z ∈ G.lie)
    {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) : σ.Ct2 B c ∈ G.lie := by
  have H := coordBondHyp σ hh hm hj hc
  have hcl := GaugeGroup.isClosed_lie hGc
  set f : Form1 N (nn h m k j) → Mat := fun B' => Ct σ.Vref B' (cm h m k j c) c.1 h with hf
  have hfa : AnalyticAt ℂ f 0 := Ct_analyticOn H hrM 0 (by
    show normC _ _ _ 0 < r0 h rM
    rw [normC_zero]; exact r0_pos hrM)
  have hline : ∀ s : ℂ, HasDerivAt (fun u : ℂ => u • B) B s := fun s => by simpa using (hasDerivAt_id s).smul_const B
  -- `f(tB) ∈ 𝔤` for the real `t` near a real `t₀` near `0`
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, AnalyticAt ℂ f ((t : ℂ) • B) ∧ f ((t : ℂ) • B) ∈ G.lie := by
    have hc0 : Continuous fun t : ℝ => ((t : ℂ)) • B := Complex.continuous_ofReal.smul continuous_const
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, ‖((t : ℂ)) • B‖ < r0 h rM := by
      refine hc0.norm.continuousAt.eventually (gt_mem_nhds ?_)
      simpa using r0_pos (h := h) hrM
    filter_upwards [h1] with t ht
    have hn := lt_of_le_of_lt (normC_le_norm (h := h) (cm h m k j c) c.1 _) ht
    exact ⟨Ct_analyticOn H hrM _ hn, Ct_mem_lie H hG hGc hLog hrM hrMG
      (fun ν z hb => coord_A_mem_lie σ hreal hLog hrM hrMG hc hb) (fun ν z => G.smul_mem_lie (hB ν z) t) hn⟩
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, fderiv ℂ f ((t : ℂ) • B) B ∈ G.lie := by
    filter_upwards [hnear.eventually_nhds] with t ht
    have ha := ht.self_of_nhds.1
    have hφ : HasDerivAt (fun u : ℂ => f (((t : ℂ) + u) • B)) (fderiv ℂ f ((t : ℂ) • B) B) 0 := by
      have hl : HasDerivAt (fun u : ℂ => ((t : ℂ) + u) • B) B 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_add (t : ℂ)).smul_const B
      exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
    refine hasDerivAt_mem_lie hG hcl hφ ?_
    have hs : Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 t) := by
      have h : Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 (t + 0)) := tendsto_const_nhds.add tendsto_id
      rwa [add_zero] at h
    filter_upwards [hs.eventually ht] with s hs'
    have := hs'.2
    push_cast at this
    exact this
  have hg := (hfa.fderiv.differentiableAt.hasFDerivAt).clm_apply (hasFDerivAt_const B (0 : Form1 N (nn h m k j)))
  have hψ := hg.comp_hasDerivAt_of_eq (0 : ℂ) (hline 0) (by simp)
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
    map_zero, zero_add, ContinuousLinearMap.flip_apply] at hψ
  have h2 := hasDerivAt_mem_lie hG hcl hψ h1
  have e : σ.Ct2 B c = (((2 : ℝ)⁻¹ : ℝ) : ℂ) • fderiv ℂ (fderiv ℂ f) 0 B B := by
    push_cast; rfl
  rw [e]
  exact G.smul_mem_lie h2 _

/-- **`C̃^{(2)}(X, Y)(c)` is symmetric and has values in `𝔤`** for `X`, `Y` with values in `𝔤`. -/
lemma Ct2bil_symm_mem (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) {X Y : Form1 N (nn h m k j)} (hX : ∀ ν z, X ν z ∈ G.lie)
    (hY : ∀ ν z, Y ν z ∈ G.lie) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) :
    Ct2bil σ.Vref X Y (cm h m k j c) c.1 h = Ct2bil σ.Vref Y X (cm h m k j c) c.1 h ∧
      Ct2bil σ.Vref X Y (cm h m k j c) c.1 h ∈ G.lie := by
  have H := coordBondHyp σ hh hm hj hc
  have hs := Ct2bil_comm_of_analytic σ.Vref (cm h m k j c) c.1 h
    (Ct_analyticOn H hrM 0 (by
    show normC _ _ _ 0 < r0 h rM
    rw [normC_zero]; exact r0_pos hrM)) X Y
  refine ⟨hs, ?_⟩
  have h1 := Ct2bil_symm_eq σ.Vref X Y (cm h m k j c) c.1 h
  rw [← hs] at h1
  have m1 := Ct2_mem_lie hG σ hh hm hj hGc hreal hLog hrM hrMG
    (B := X + Y) (fun ν z => hG.add_mem _ (hX ν z) _ (hY ν z)) hc
  have m2 := Ct2_mem_lie hG σ hh hm hj hGc hreal hLog hrM hrMG hX hc
  have m3 := Ct2_mem_lie hG σ hh hm hj hGc hreal hLog hrM hrMG hY hc
  have m4 : Ct2 σ.Vref (X + Y) (cm h m k j c) c.1 h - Ct2 σ.Vref X (cm h m k j c) c.1 h -
      Ct2 σ.Vref Y (cm h m k j c) c.1 h ∈ G.lie := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact hG.add_mem _ (hG.add_mem _ m1 _ (G.neg_mem_lie m2)) _ (G.neg_mem_lie m3)
  rw [← h1] at m4
  have e : Ct2bil σ.Vref X Y (cm h m k j c) c.1 h = (((2 : ℝ)⁻¹ : ℝ) : ℂ) •
      (Ct2bil σ.Vref X Y (cm h m k j c) c.1 h + Ct2bil σ.Vref X Y (cm h m k j c) c.1 h) := by
    rw [← two_smul ℂ, smul_smul]; push_cast; rw [inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [e]
  exact G.smul_mem_lie m4 _

end Second

omit [NeZero N] in
lemma herm_of_mem_lie {X : Mat} (hX : X ∈ G.lie) : Xᴴ = X := (GaugeGroup.mem_lie_iff.1 hX).2

omit [NeZero N] in
lemma pairLB_mulW_symm (S : SeqDom) (w : LBond S → ℂ) (X Y : LBond S → Mat) :
    pairLB S N X (mulW w Y) = pairLB S N Y (mulW w X) := by
  change wpair _ X _ = wpair _ Y _
  rw [wpair_apply, wpair_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [mulW, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_smul, ntr, Matrix.trace_smul]
  rw [Matrix.trace_mul_comm]

/-- **The form of the unit lattice at the background is real and symmetric** (see the module documentation), at a
background on a support `W` which contains the neighbourhood of the Dirichlet domain. -/
theorem unitBil_background (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) :
    ∃ (M₁ m₁ R₁ : ℕ) (ϱ a₉ : ℝ), 0 < a₉ ∧ 1 ≤ m₁ ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
    ∀ ΩD : Set (Tor (ellT S.L S.mT)), (oldSeq S n).IsWide ΩD → ∀ mc ≤ S.mM, M₁ ≤ S.L ^ mc →
      (ΩD = Set.univ ∨ ∃ C : Set (Tor (ellT S.L S.mT)),
        C ⊆ Lattices.Lat (ellT S.L S.mT) (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) ∧
        ΩD = ⋃ c ∈ C, Lattices.cell (((S.L ^ mc : ℕ) : ℝ) * sp S.L S.k 0) c) →
      (∀ z, (∃ Y₀ ∈ S.Ω (n + 1), dist z Y₀ ≤ 3 * sp S.L S.k (n + 1)) → z ∈ ΩD) →
    ∀ W : Set (Site (SequenceAverages.N0 S)), RetainedBaseNeighbourhood (oldSeq S n) m₁ R₁ ΩD W →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → LatticeKappa.IsGField G U →
      (∀ i x, ¬(x ∈ W ∧ x + unit _ i ∈ W) → U i x = 1) → RetainedBaseFieldBounds (S := S) hG W U α₀ →
      ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a₉ →
    ∀ {rM r : ℝ}, 0 < rM →
      (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
        (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) →
      rM ≤ r / (16 * Lr (hS S)) →
    ∀ (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = RetainedGauge.averaged S U n → σ.IsReal →
    ∀ X Y : Form1 N (nn (hS S) S.mT S.k n), (∀ μ z, X μ z ∈ G.lie) → (∀ μ z, Y μ z ∈ G.lie) →
      (∀ ν z, (ν, z) ∉ bO S n → X ν z = 0) → (∀ ν z, (ν, z) ∉ bO S n → Y ν z = 0) →
      (unitBil hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ X Y).im = 0 ∧
      unitBil hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ X Y =
        unitBil hG S n ΩD U (current (aC (oldSeq S n)) hG U) σ Y X := by
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  set h := hS R₀ with hhdef
  have hLh : R₀.L = 2 * h + 1 := SequenceAverages.L_eq R₀
  have hh1 : 1 ≤ h := by omega
  obtain ⟨m₁, R₁, ρS, cS, δ, B₁, -, hm₁2, hcS, -, -, hside⟩ := unit_side_on_support hG hGc hconn R₀ 0
  obtain ⟨εP, hεP, hRegP⟩ := RetainedRegionalRegularAverages.retained_regional_plaq_averages G hGc h hh1
  obtain ⟨εR, hεR, hRegR⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc h hh1
  obtain ⟨c₀, hc₀, hBtS⟩ := Btil_real_step hG hGc h
  set Lr' : ℝ := (R₀.L : ℝ) with hLr'
  have hLr0 : (0 : ℝ) < Lr' := by rw [hLr']; exact_mod_cast R₀.Lpos
  set a₉ : ℝ := min cS (min c₀ (min εP (εR / Lr' ^ 2))) with ha₉
  have ha₉0 : 0 < a₉ := lt_min hcS (lt_min hc₀ (lt_min hεP (div_pos hεR (by positivity))))
  refine ⟨R₀.L ^ (m₁ + 3), m₁, R₁, max ρS (24 * Lr'), a₉, ha₉0, by omega, ?_⟩
  intro S n hSL hn hMM hϱ ΩD hW mc hmcM hMc hcells hΩD W hNb U α₀ hα₀ hUG hUW hUB hMα rM r hrM hLog hrMG σ hσ hreal X Y hX hY
    hX0 hY0
  -- the step: block exponents, separations, sizes
  have hhS : hS S = h := hS_eq_of_L hSL
  have hL3S : 3 ≤ S.L := S.three_le_L
  have hLS : (S.L : ℝ) = Lr' := by rw [hLr']; exact_mod_cast hSL
  have hLpos : 0 < S.L := S.Lpos
  have hMM' : S.L ^ (m₁ + 3) ≤ S.L ^ S.mM := by rwa [← hSL] at hMM
  have hm₁M3 : m₁ + 3 ≤ S.mM := S.le_mM_of_pow_le hMM'
  have hm₁M : m₁ ≤ S.mM := by omega
  have hm₁c : m₁ ≤ mc := (Nat.le_add_right m₁ 3).trans
    ((Nat.pow_le_pow_iff_right (by omega : 1 < R₀.L)).1 (by rw [← hSL] at hMc ⊢; exact hMc))
  have hmMT : S.mM ≤ S.mT := S.mM_le
  have hLm1 : 1 ≤ S.L ^ m₁ := Nat.one_le_pow _ _ hLpos
  have hRM24 : 24 * S.L ≤ S.R * S.L ^ S.mM := by
    have h1 := (le_max_right _ _).trans hϱ
    rw [← hLS] at h1
    exact_mod_cast h1
  have hRM5 : (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 * S.L ≤ S.R * S.L ^ S.mM)
  have h10' : 10 * S.L ^ m₁ < S.L ^ S.mT := S.ten_mul_pow_lt_pow_mT hMM'
  have hnl : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l := by
    intro l
    unfold nn
    rw [← SequenceAverages.L_eq]
    have h2 : S.L ^ 2 ≤ S.L ^ (S.mT + (S.k - l)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hLe := SequenceAverages.L_eq S
    have h3 : 3 * S.L ≤ S.L ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hL3S
    omega
  have hh1S : 1 ≤ hS S := by rw [hhS]; exact hh1
  have hmT1 : 1 ≤ S.mT := S.one_le_mT
  -- numerics of the smallness
  have hM1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hLpos
  have hα₀a : α₀ ≤ a₉ := le_trans (le_mul_of_one_le_left hα₀.le hM1) hMα
  have hA3 : a₉ ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hA4 : a₉ ≤ εP := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hA5 : a₉ ≤ εR / Lr' ^ 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hαR : (S.L : ℝ) ^ 2 * α₀ ≤ εR := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < Lr' ^ 2)).1 (hα₀a.trans hA5)
    rw [hLS]; linarith only [h1]
  have hNear : RegularNear hG S n W U α₀ := regularNear_of_neighbourhood hG hn (by omega) hΩD hNb hUG hUB
  -- the operators at the background, at the block size `L^{m_c}` of the cells of the Dirichlet domain
  have hprod : (((retainedBaseReblock (oldSeq S n) mc hmcM (retained_base_cells (S := oldSeq S n) hmcM)).R * (retainedBaseReblock (oldSeq S n) mc hmcM (retained_base_cells (S := oldSeq S n) hmcM)).L ^
      (retainedBaseReblock (oldSeq S n) mc hmcM (retained_base_cells (S := oldSeq S n) hmcM)).mM : ℕ) : ℝ) = ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    exact_mod_cast RetainedVariational.retained_plaquette_reblock_product (oldSeq S n) hmcM
      (retained_base_cells (S := oldSeq S n) hmcM)
  have hgrid : ∃ C : Set (Tor (ellT S.L S.mT)),
      C ⊆ Lattices.Lat (ellT S.L S.mT) (WalkLocal.sM (retainedBaseReblock (oldSeq S n) mc hmcM (retained_base_cells (S := oldSeq S n) hmcM)) 0) ∧
      ΩD = ⋃ x ∈ C, Lattices.cell (WalkLocal.sM (retainedBaseReblock (oldSeq S n) mc hmcM (retained_base_cells (S := oldSeq S n) hmcM)) 0) x := by
    rcases hcells with h | h
    · refine ⟨_, subset_rfl, h.trans (Set.eq_univ_of_forall fun x => ?_).symm⟩
      obtain ⟨y, hy, hxy⟩ := Lattices.cells_cover (p := ellT S.L S.mT)
        (mul_pos (Nat.cast_pos.2 (pow_pos S.Lpos mc)) (Lattices.sp_pos (k := S.k) S.Lpos 0)) x
      exact Set.mem_iUnion₂.2 ⟨y, hy, hxy⟩
    · exact h
  have h16 : (16 : ℝ) ≤ ellT S.L S.mT := by
    have h2 : (10 : ℝ) ≤ (S.L : ℝ) ^ S.mT := by exact_mod_cast (by omega : 10 ≤ S.L ^ S.mT)
    unfold ellT
    linarith only [h2]
  have hop := UnitSide.of_reblock hG (oldSeq S n) mc hmcM (retained_base_cells (S := oldSeq S n) hmcM)
    (hside (retainedBaseReblock (oldSeq S n) mc hmcM (retained_base_cells (S := oldSeq S n) hmcM)) hSL hm₁c (by rw [hprod]; exact (le_max_left _ _).trans hϱ) h16
      h10' ΩD ((isWide_reblock (oldSeq S n) mc hmcM (retained_base_cells (S := oldSeq S n) hmcM) ΩD).2 hW) hgrid W hNb U α₀
      hα₀.le (hα₀a.trans (min_le_left _ _)) hUG hUW (WalkFamilies.baseFieldBounds_oldSeq hG S n hUB))
  set J := current (aC (oldSeq S n)) hG U with hJdef
  have hT1 : ∀ A ∈ retainedRealForms (S := oldSeq S n) hG ΩD, piF1 hG ((oldSeq S n).ef ⁻¹' ΩD)
      (dirichletG1Operator (S := oldSeq S n) hG ΩD U J (piF1 hG ((oldSeq S n).ef ⁻¹' ΩD) A)) ∈
        retainedRealForms (S := oldSeq S n) hG ΩD :=
    fun A hA => by rw [hA.1]; exact hop.top A hA
  have hG1 := retainedFluctuation_cinv_mem_real (S := oldSeq S n) hG ΩD U _ hop.fine hT1
  have hLre : ∀ ν : LBond (oldSeq S n) → Mat, (∀ c, ν c ∈ G.lie) → ∀ c,
      retainedLayerInverseL (S := oldSeq S n) hG ΩD U (dirichletG1 (S := oldSeq S n) hG ΩD U J) ν c ∈ G.lie :=
    fun ν hν => retainedLayerInverseL_mem_lie (S := oldSeq S n) hG ΩD U _ (fun A hA => hop.averageReal A hA.2) hG1
      (cinv_P (T := dirichletG1Operator (S := oldSeq S n) hG ΩD U J)
        (piF1_idem hG ((oldSeq S n).ef ⁻¹' ΩD))) ν hν
  have hXe := embB_mem_lie S n hX
  have hYe := embB_mem_lie S n hY
  -- the first term
  have h1im : (pairLB (oldSeq S n) N (embB S n X) (firstOp hG S n ΩD U J (embB S n Y))).im = 0 := by
    have hF : ∀ c, firstOp hG S n ΩD U J (embB S n Y) c ∈ G.lie := fun c => by
      have h2 : (((c.ac : ℝ) : ℂ) ^ 2)⁻¹ • embB S n Y c ∈ G.lie := by
        have e : (((c.ac : ℝ) : ℂ) ^ 2)⁻¹ = (((c.ac ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [e]
        exact G.smul_mem_lie (hYe c) _
      show retainedLayerInverseL (S := oldSeq S n) hG ΩD U (dirichletG1 (S := oldSeq S n) hG ΩD U J)
        (embB S n Y) c - (((c.ac : ℝ) : ℂ) ^ 2)⁻¹ • embB S n Y c ∈ G.lie
      rw [sub_eq_add_neg]
      exact hG.add_mem _ (hLre _ hYe c) _ (G.neg_mem_lie h2)
    change (wpair (fun c : LBond (oldSeq S n) => ((c.ac ^ 4 : ℝ) : ℂ)) _ _).im = 0
    exact CoreLean.BlockFormDirichlet.wpair_real _ _ _ (fun c => herm_of_mem_lie (hXe c)) (fun c => herm_of_mem_lie (hF c))
  have h1s : pairLB (oldSeq S n) N (embB S n X) (firstOp hG S n ΩD U J (embB S n Y)) =
      pairLB (oldSeq S n) N (embB S n Y) (firstOp hG S n ΩD U J (embB S n X)) := by
    simp only [firstOp, LinearMap.sub_apply, map_sub]
    rw [pairLB_mulW_symm (oldSeq S n) _ (embB S n X)]
    have h := retainedLayerInverseL_symm (S := oldSeq S n) hG ΩD U _ hop.layer hop.symm (embB S n X) (embB S n Y)
    exact congrArg (· - _) (h.symm.trans (pairLB_symm (oldSeq S n) N _ _))
  -- the term of the current
  have hJre : ∀ i x, J i x ∈ G.lie := fun i x => current_mem_lie hG _ (fun μ y => hUG μ y) i x
  have hCt := fun {c} (hc : c ∈ σ.cset) =>
    Ct2bil_symm_mem hG σ hh1S hmT1 hn hGc hreal hLog hrM hrMG hX hY hc
  have h2h := hmap_mem_lie σ hh1S hmT1 hn hG hGc hreal hLog hrM hrMG
    (D := fun c => Ct2bil σ.Vref X Y (cm (hS S) S.mT S.k n c) c.1 (hS S)) fun c hc => (hCt hc).2
  have h2im : (pairForm1 (aC (oldSeq S n)) (dirichletH1 (S := oldSeq S n) hG ΩD U J
      (embB S n (σ.hmap fun c => Ct2bil σ.Vref X Y (cm (hS S) S.mT S.k n c) c.1 (hS S)))) J).im = 0 := by
    have hH := (hop.real _ (embB_mem_lie S n h2h)).2
    refine (congrArg Complex.im (pairForm1_apply' (n := SequenceAverages.N0 (oldSeq S n)) (aC (oldSeq S n)) _ J)).trans ?_
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun μ _ => ?_
    refine (congrArg Complex.im (wpair_apply _ _ _)).trans ?_
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    have e : aC (oldSeq S n) ^ 4 = ((a0 (oldSeq S n) ^ 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [e, Complex.im_ofReal_mul]
    exact mul_eq_zero_of_right _ (SFBounds.ntr_herm_im (herm_of_mem_lie (hH μ x)) (herm_of_mem_lie (hJre μ x)))
  have h2s : (σ.hmap fun c => Ct2bil σ.Vref X Y (cm (hS S) S.mT S.k n c) c.1 (hS S)) =
      σ.hmap fun c => Ct2bil σ.Vref Y X (cm (hS S) S.mT S.k n c) c.1 (hS S) := by
    unfold CoordSetting.hmap
    exact Finset.sum_congr rfl fun c hc => congrArg (fun Z => deltaB (cb (hS S) S.mT S.k n c) (σ.qinv c Z)) (hCt hc).1
  -- the term of the averages
  have hRegP' : RetainedRegionalRegularAverages.RegionalPlaqAveragesAt G (hS S) εP := by rw [hhS]; exact hRegP
  have hRegR' : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) εR := by rw [hhS]; exact hRegR
  have hB := hBtS S hhS hRegP' hRegR' hNear hα₀.le (hα₀a.trans hA4) hαR (by omega) hRM5 hn (hnl n) (hα₀a.trans hA3)
  have h3im : (G2bil S n σ.Vref X Y).im = 0 := by
    unfold G2bil
    rw [hσ, Complex.im_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun x _ => SFBounds.ntr_herm_im (herm_of_mem_lie (hB X hX hX0 y x))
      (herm_of_mem_lie (hB Y hY hY0 y x))
  have h3s : G2bil S n σ.Vref X Y = G2bil S n σ.Vref Y X := by
    unfold G2bil
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [ntr]
    rw [Matrix.trace_mul_comm]
  have key : ∀ a b c : ℂ, a.im = 0 → b.im = 0 → c.im = 0 → (a - 2 * b + c).im = 0 := fun a b c ha hb hc => by
    simp [ha, hb, hc]
  refine ⟨key _ _ _ h1im h2im h3im, ?_⟩
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) h1s (congrArg (fun F => 2 * pairForm1 (aC (oldSeq S n))
    (dirichletH1 (S := oldSeq S n) hG ΩD U J (embB S n F)) J) h2s)) h3s

end RetainedUnit
end CoreLean
