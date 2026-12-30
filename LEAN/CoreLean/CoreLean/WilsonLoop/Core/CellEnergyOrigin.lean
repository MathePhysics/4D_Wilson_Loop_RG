module

public import CoreLean.WilsonLoop.Core.ActionFamily
public import CoreLean.WilsonLoop.Core.CellAtOrigin
public import CoreLean.WilsonLoop.Core.CellTermsRest
public import CoreLean.WilsonLoop.Core.MinimalTermCovariance
public import CoreLean.WilsonLoop.Core.PairSpaceNearTrivial

/-!
# The energy of a cell by the terms of the cell at the origin

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`: the second derivative of the sum of a cell at the affine field about a site of the cell is, up to an exponentially small error, the sum of the second derivatives of the terms of the cell at the origin at the affine field with the cut-off. The cell is carried to the origin by the translations of the grid, under which the terms are covariant. The domains in the box of the cell which do not fit into half the torus, for which `def:regular-terms`(v) says nothing, are large, so that their terms are exponentially small.

* `iteratedDeriv_two_line`: the second derivative along a real line.
* `RegularFamily.iteratedDeriv_two_term`: a term along the affine field by a field which agrees with it near the domain.
* `exists_norm_cellEnergy_le_origin`: the statement.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator Pointwise

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages RetainedSmallField RetainedGauge PairConcrete Polarisation
open _root_.CoreLean.GaugeGroup

/-! ### Second derivatives along a line -/

/-- **The second derivative along a real line** of a function which is holomorphic at zero. -/
theorem iteratedDeriv_two_line {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : V → ℂ} (h : AnalyticAt ℂ φ 0) (v : V) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ φ ((s : ℂ) • v)) 0 ∧ iteratedDeriv 2 (fun s : ℝ ↦ φ ((s : ℂ) • v)) 0 = iteratedFDeriv ℂ 2 φ 0 ![v, v] := by
  obtain ⟨q, hq⟩ : ∃ q : ℂ → ℂ, q = fun z ↦ φ (z • v) := ⟨_, rfl⟩
  have hl : ∀ z : ℂ, HasDerivAt (fun z : ℂ ↦ z • v) v z := fun z ↦ by simpa using (hasDerivAt_id z).smul_const v
  have hqa : AnalyticAt ℂ q 0 := by
    rw [hq]
    exact AnalyticAt.comp_of_eq h (analyticAt_id.smul analyticAt_const) (zero_smul ℂ v)
  have ht : Tendsto (fun z : ℂ ↦ z • v) (𝓝 0) (𝓝 0) := (hl 0).continuousAt.tendsto.trans (by rw [zero_smul])
  -- the first derivative near zero
  have h1 : deriv q =ᶠ[𝓝 0] fun z ↦ fderiv ℂ φ (z • v) v := by
    filter_upwards [ht.eventually h.eventually_analyticAt] with z hz
    rw [hq]
    exact (hz.differentiableAt.hasFDerivAt.comp_hasDerivAt z (hl z)).deriv
  have h2 : deriv (deriv q) 0 = iteratedFDeriv ℂ 2 φ 0 ![v, v] := by
    have h3 : HasDerivAt (fun z : ℂ ↦ fderiv ℂ φ (z • v)) (fderiv ℂ (fderiv ℂ φ) 0 v) 0 :=
      h.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) (hl 0) (zero_smul ℂ v).symm
    have h7 : HasDerivAt (fun z : ℂ ↦ fderiv ℂ φ (z • v) v) (fderiv ℂ (fderiv ℂ φ) 0 v v) 0 :=
      ((ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp_hasDerivAt (0 : ℂ) h3)
    exact (h1.deriv_eq.trans h7.deriv).trans (iteratedFDeriv_two_apply φ 0 ![v, v]).symm
  have hof : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝 0) (𝓝 0) := Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
  have h4 : deriv (fun s : ℝ ↦ q s) =ᶠ[𝓝 0] fun s : ℝ ↦ deriv q s := by
    filter_upwards [hof.eventually hqa.eventually_analyticAt] with s hs
    exact hs.differentiableAt.hasDerivAt.comp_ofReal.deriv
  have e : (fun s : ℝ ↦ φ ((s : ℂ) • v)) = fun s : ℝ ↦ q s := by rw [hq]
  rw [e]
  refine ⟨?_, ?_⟩
  · have h5 : ContDiffAt ℝ 2 q (((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero]
      exact hqa.contDiffAt.restrict_scalars ℝ
    exact h5.comp (0 : ℝ) Complex.ofRealCLM.contDiff.contDiffAt
  · rw [iteratedDeriv_succ, iteratedDeriv_one, h4.deriv_eq, ← h2]
    have h6 : HasDerivAt (deriv q) (deriv (deriv q) 0) (((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero]
      exact hqa.deriv.differentiableAt.hasDerivAt
    exact h6.comp_ofReal.deriv

/-- The second derivative of a finite sum. -/
theorem iteratedDeriv_two_sum {ι : Type*} {g : ι → ℝ → ℂ} : ∀ (T : Finset ι), (∀ i ∈ T, ContDiffAt ℝ 2 (g i) 0) → ContDiffAt ℝ 2 (fun s ↦ ∑ i ∈ T, g i s) 0 ∧ iteratedDeriv 2 (fun s ↦ ∑ i ∈ T, g i s) 0 = ∑ i ∈ T, iteratedDeriv 2 (g i) 0 := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨by simpa using contDiffAt_const, by simp⟩
  | insert i T hi ih =>
    intro h
    obtain ⟨h1, h2⟩ := ih fun j hj ↦ h j (mem_insert_of_mem hj)
    have h3 := h i (mem_insert_self i T)
    have e : (fun s ↦ ∑ j ∈ insert i T, g j s) = g i + fun s ↦ ∑ j ∈ T, g j s := by
      funext s
      rw [sum_insert hi]
      rfl
    rw [e, sum_insert hi, ← h2]
    exact ⟨h3.add h1, iteratedDeriv_add h3 h1⟩

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The terms along the affine field -/

omit [NeZero N] in
/-- A term reads the field on the bonds near its domain only. -/
theorem fieldTerm_congr_of_eqOn {S : SeqDom} (hG : G.LieInput) (E : TermFamily (N := N) S) (X : Set (Tor (ellT S.L S.mT))) (z : Tor (ellT S.L S.mT)) {A A' : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG}
    (h : ∀ c ∈ PB S X, A c.1 c.2 = A' c.1 c.2) : fieldTerm hG E X z A = fieldTerm hG E X z A' := by
  refine congrArg (fun q ↦ E X q z) (currentPair_local S hG X (V := expMul (aC S) (liftForm hG A) fun _ _ ↦ 1) (V' := expMul (aC S) (liftForm hG A') fun _ _ ↦ 1) fun c hc ↦ ?_)
  simp only [expMul, liftForm, h c hc]

/-- The bonds which the pair of a set reads are near its sites. -/
theorem exists_shiftSite_of_mem_PB {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {c : Fin 4 × Site (SequenceAverages.N0 S)} (hc : c ∈ PB S X) : ∃ x ∈ fineSet S X, ∃ s : Fin 4 → ℤ, (∀ i, |s i| ≤ 1) ∧ c.2 = shiftSite x s := by
  simp only [PB, nbhd, Set.mem_iUnion, exists_prop] at hc
  obtain ⟨b, hb, ν, hν, hc⟩ := hc
  have h1 : ∀ ρ i : Fin 4, |(Pi.single ρ 1 : Fin 4 → ℤ) i| ≤ 1 := fun ρ i ↦ by
    by_cases h : i = ρ
    · subst h; simp
    · simp [h]
  have h2 : ∀ i, |((-Pi.single ν 1 + Pi.single b.1 1 : Fin 4 → ℤ)) i| ≤ 1 := fun i ↦ by
    have hν' : ν ≠ b.1 := hν
    simp only [Pi.add_apply, Pi.neg_apply]
    by_cases h : i = ν
    · subst h; simp [Pi.single_eq_of_ne hν']
    · by_cases h' : i = b.1
      · subst h'; simp [Pi.single_eq_of_ne h]
      · simp [h, h']
  have h0 : b.2 = shiftSite b.2 0 := by funext i; simp [shiftSite]
  refine ⟨b.2, hb.1, ?_⟩
  rcases hc with hc | hc <;> simp only [plaqPos, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  · rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨0, fun i ↦ by simp, h0⟩
    · exact ⟨_, h1 ν, add_unit_eq_shiftSite _ _⟩
    · exact ⟨_, h1 b.1, add_unit_eq_shiftSite _ _⟩
    · exact ⟨0, fun i ↦ by simp, h0⟩
  · rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨-Pi.single ν 1, fun i ↦ by rw [Pi.neg_apply, abs_neg]; exact h1 ν i, sub_unit_eq_shiftSite _ _⟩
    · exact ⟨0, fun i ↦ by simp, (sub_add_cancel _ _).trans h0⟩
    · exact ⟨_, h2, by rw [sub_unit_eq_shiftSite, add_unit_eq_shiftSite, shiftSite_shiftSite]⟩
    · exact ⟨-Pi.single ν 1, fun i ↦ by rw [Pi.neg_apply, abs_neg]; exact h1 ν i, sub_unit_eq_shiftSite _ _⟩

section Field

variable {n : ℕ} [NeZero n]

omit [NeZero N] in
/-- The affine field about a translated site. -/
theorem constCurvatureForm_sub (a : ℝ) (x₀ c : Site n) (F : Fin 4 → Fin 4 → Mat) (ν : Fin 4) (x : Site n) : constCurvatureForm a (x₀ - c) F ν (x - c) = constCurvatureForm a x₀ F ν x := by
  rw [constCurvatureForm_apply, constCurvatureForm_apply]
  simp only [Pi.sub_apply, sub_sub_sub_cancel_right]

omit [NeZero N] in
/-- The translated field with the cut-off is the affine field near the box of a quarter of the side. -/
theorem cutoffAffineField_sub_shiftSite (hn : 16 ≤ n) (a : ℝ) (x₀ c : Site n) (F : Fin 4 → Fin 4 → Mat) (ν : Fin 4) {x : Site n} (hx : Blocks.dinf x c ≤ n / 4) {s : Fin 4 → ℤ} (hs : ∀ i, |s i| ≤ 1) :
    cutoffAffineField a (x₀ - c) F ν (shiftSite x s - c) = constCurvatureForm a x₀ F ν (shiftSite x s) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 : shiftSite x s - c = shiftSite (x - c) s := by
    funext i
    simp only [shiftSite, Pi.sub_apply]
    ring
  have h2 : ∀ i, |relCoord (x - c) i| ≤ 1 / 4 := fun i ↦ by
    have h3 : ((x - c) i).valMinAbs.natAbs ≤ n / 4 := (Blocks.cd_le_dinf x c i).trans hx
    have h4 : 4 * |((x - c) i).valMinAbs| ≤ n := by
      rw [Int.abs_eq_natAbs]
      omega
    have h5 : 4 * |(((x - c) i).valMinAbs : ℝ)| ≤ n := by exact_mod_cast h4
    rw [relCoord, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    linarith only [h5]
  rw [← constCurvatureForm_sub a x₀ c, h1]
  exact cutoffAffineField_eq a _ F ν fun i ↦ (relCoord_shiftSite h2 (fun i ↦ by have := hs i; omega) i).2

omit [NeZero N] in
theorem cutoffAffineField_cast_eq {m : ℕ} [NeZero m] (h : n = m) (hn : 16 ≤ n) (a : ℝ) (x₀ c : Site n) (F : Fin 4 → Fin 4 → Mat) (ν : Fin 4) {x : Site n} (hx : Blocks.dinf x c ≤ n / 4) {s : Fin 4 → ℤ} (hs : ∀ i, |s i| ≤ 1) :
    cutoffAffineField a ((x₀ - c).cast h) F ν (shiftSite (x.cast h) s - c.cast h) = constCurvatureForm a x₀ F ν (shiftSite x s) := by
  subst h
  exact cutoffAffineField_sub_shiftSite hn a x₀ c F ν hx hs

omit [NeZero N] [NeZero n] in
theorem Form1.cast_shiftSite {m : ℕ} (h : n = m) (L : Form1 N n) (ν : Fin 4) (x : Site n) (s : Fin 4 → ℤ) : Form1.cast h L ν (shiftSite (x.cast h) s) = L ν (shiftSite x s) := by
  subst h
  rfl

/-- The configuration of a real field has its values in the group. -/
theorem isGField_expMul_one (a : ℝ) {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lie) : LatticeKappa.IsGField G (expMul (a : ℂ) A 1) := fun μ x ↦
  G.carrier.mul_mem ((hA μ x).2 a) G.carrier.one_mem

end Field

/-- **The norm of the translated field with the cut-off on a set.** -/
theorem exists_xNormF_cutoffAffineField_le : ∃ C : ℝ, 0 < C ∧ ∀ {S : SeqDom} (X : Set (Tor (ellT S.L S.mT))) {j : ℕ}, j ≤ S.k → 32 ≤ nn (hS S) S.mT S.k j → ∀ {β : ℝ}, 0 < β → β < 1 → ∀ {x₀ : Site (SequenceAverages.N0 S)}, (∀ i, |relCoord x₀ i| ≤ 1 / 16) →
    ∀ (c : Site (SequenceAverages.N0 S)) {F : Fin 4 → Fin 4 → Mat} {f : ℝ}, (∀ κ ν, ‖F κ ν‖ ≤ f) → xNormF S X j β (fun ν x ↦ cutoffAffineField (a0 S) x₀ F ν (x - c)) ≤ C * (sp S.L S.k j ^ 2 * nn (hS S) S.mT S.k j * f) := by
  obtain ⟨C, hC, hbound⟩ := exists_cutoffAffineField_bounds (N := N)
  refine ⟨C, hC, fun {S} X {j} hj hnn {β} hβ hβ1 {x₀} hx₀ c {F f} hF ↦ ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = nn (hS S) S.mT S.k j := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = sp S.L S.k j := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Lattices.sp_pos S.Lpos _
  have ha0 : 0 < a0 S := a0_pos _
  have hL0 : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) _
  have hsa : s = (S.L : ℝ) ^ j * a0 S := hs
  have hm1 : (32 : ℝ) ≤ m := by rw [hm]; exact_mod_cast hnn
  have hf : 0 ≤ f := (norm_nonneg _).trans (hF 0 0)
  have hN : ((SequenceAverages.N0 S : ℕ) : ℝ) = (S.L : ℝ) ^ j * m := by rw [hm, N0_eq_mul_nn S hj]; push_cast; rfl
  have hN16 : 16 ≤ SequenceAverages.N0 S := by
    rw [N0_eq_mul_nn S hj]
    have := Nat.mul_le_mul (Nat.one_le_pow j S.L S.Lpos) hnn
    omega
  obtain ⟨hv, hd1, hd2⟩ := hbound (SequenceAverages.N0 S) hN16 ha0 hx₀ hF
  have hsh : ∀ x μ : _, x + unit (SequenceAverages.N0 S) μ - c = x - c + unit (SequenceAverages.N0 S) μ := fun x μ ↦ add_sub_right_comm x _ c
  rw [← hm, ← hs]
  refine xNormF_le_of_differences X j hβ hβ1 (m₁ := C * (a0 S * f)) (m₂ := C * (a0 S * f / (SequenceAverages.N0 S : ℕ))) (fun ν x ↦ hv ν (x - c)) (fun ν x μ ↦ ?_) (fun ν x μ ρ ↦ ?_) ?_ ?_ ?_
  · rw [hsh]
    exact hd1 ν (x - c) μ
  · rw [hsh, hsh, hsh]
    exact hd2 ν (x - c) μ ρ
  · rw [← hs, hN, hsa]
    exact le_of_eq (by ring)
  · rw [← hs]
    have e : s ^ 2 * ((a0 S)⁻¹ * (C * (a0 S * f))) = C * (s ^ 2 * 1 * f) := by field_simp
    rw [e]
    gcongr
    linarith only [hm1]
  · rw [← hs, hN]
    have e : s ^ 2 * ((S.L : ℝ) ^ j * ((a0 S)⁻¹ * (C * (a0 S * f / ((S.L : ℝ) ^ j * m))))) = C * (s ^ 2 * (1 / m) * f) := by field_simp
    rw [e]
    gcongr
    exact ((div_le_one (by linarith only [hm1])).2 (by linarith only [hm1])).trans (by linarith only [hm1])

section Cell

variable {C : CubeSystem} {P : PairSpaceParams N C G} {n : ℕ} {hn : n + 1 ≤ C.k}

/-- A point of a domain of the grid as a point of the lattice `T^{(j)}`. -/
theorem exists_levelPoint_mem_polDomains {X : Finset (C.pi (n + 1) hn).Idx} (hX : X ∈ Cubes.domains (C.pi (n + 1) hn).num) {z : (C.cells (n + 1) hn).Idx} (hz : z ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites X)) :
    ∃ y, C.emb ((C.cells (n + 1) hn).centre z) = levelPoint C.seqDom (n + 1) y ∧ C.toTorus ((C.pi (n + 1) hn).unionSites X) ∈ polDomains C.seqDom hn (levelPoint C.seqDom (n + 1) y) := by
  classical
  obtain ⟨y, hy⟩ := levelCell_bijective (C := C) (hn := hn) |>.2 z
  refine ⟨y, ?_, pairDomains_subset (hn := hn) (T := {(z, X)}) (fun q hq ↦ by rw [mem_singleton.1 hq]; exact ⟨hX, hz⟩) y (mem_image.2 ⟨(z, X), mem_filter.2 ⟨mem_singleton_self _, hy.symm⟩, rfl⟩)⟩
  rw [← hy]
  exact emb_centre_levelCell y

/-- **A term along a field**: its second derivative along `s ↦ e^{i a₀ s L}` is that of the term at any field which agrees with `L` near the domain. -/
theorem RegularFamily.iteratedDeriv_two_term (E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)) {ρ₀ E₀ κ : ℝ} (h : HasFieldBounds P.setting.pair hn E.toTermFamily ρ₀ E₀ κ) (hρ₀ : 0 < ρ₀)
    {X : Finset (C.pi (n + 1) hn).Idx} (hX : X ∈ Cubes.domains (C.pi (n + 1) hn).num) {z : (C.cells (n + 1) hn).Idx} (hz : z ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites X)) {L : Form1 N C.size} {A : Form1 N (SequenceAverages.N0 C.seqDom)} (hL : ∀ μ x, L μ x ∈ G.lieC)
    (hLA : ∀ ν, ∀ x ∈ (C.pi (n + 1) hn).unionSites X, ∀ s : Fin 4 → ℤ, (∀ i, |s i| ≤ 1) → A ν (shiftSite (x.cast C.size_eq_N0) s) = L ν (shiftSite x s)) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ E X (PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites X) (expMul (C.spacing 0 : ℂ) ((s : ℂ) • L) 1)) z) 0 ∧
      iteratedDeriv 2 (fun s : ℝ ↦ E X (PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites X) (expMul (C.spacing 0 : ℂ) ((s : ℂ) • L) 1)) z) 0 =
        iteratedFDeriv ℂ 2 (fieldTerm P.setting.hG E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites X)) (C.emb ((C.cells (n + 1) hn).centre z))) 0 ![formProjL C.seqDom P.setting.hG A, formProjL C.seqDom P.setting.hG A] := by
  obtain ⟨B, hB⟩ : ∃ B : Fin 4 → Site (SequenceAverages.N0 C.seqDom) → G.lieCSubmodule P.setting.hG, B = fun μ x ↦ ⟨Form1.cast C.size_eq_N0 L μ x, by rw [Form1.cast_apply_eq]; exact hL _ _⟩ := ⟨_, rfl⟩
  have hBL : ∀ s : ℝ, C.ofLiftForm ((s : ℂ) • B) = (s : ℂ) • L := fun s ↦ by
    funext μ x
    rw [CubeSystem.ofLiftForm, Form1.cast_apply_eq, hB]
    simp only [liftForm, Pi.smul_apply, Submodule.coe_smul, Form1.cast_apply_eq, Site.cast_cast_symm, Site.cast_symm_cast]
  have hBA : ∀ s : ℝ, ∀ c ∈ PB C.seqDom (C.toTorus ((C.pi (n + 1) hn).unionSites X)), ((s : ℂ) • B) c.1 c.2 = ((s : ℂ) • formProjL C.seqDom P.setting.hG A) c.1 c.2 := fun s c hc ↦ by
    obtain ⟨x', hx', t, ht, hxt⟩ := exists_shiftSite_of_mem_PB hc
    rw [C.fineSet_toTorus] at hx'
    obtain ⟨x, hx, rfl⟩ := hx'
    simp only [Pi.smul_apply]
    congr 1
    refine Subtype.ext ?_
    have h1 : A c.1 c.2 = L c.1 (shiftSite x t) := by rw [hxt]; exact hLA c.1 x hx t ht
    have h2 : ((formProjL C.seqDom P.setting.hG A c.1 c.2 : G.lieCSubmodule P.setting.hG) : Mat) = A c.1 c.2 := lieCProj_coe P.setting.hG (show A c.1 c.2 ∈ G.lieC by rw [h1]; exact hL _ _)
    rw [h2, h1, hB]
    change Form1.cast C.size_eq_N0 L c.1 c.2 = _
    rw [hxt, Form1.cast_shiftSite]
  have key : (fun s : ℝ ↦ E X (PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites X) (expMul (C.spacing 0 : ℂ) ((s : ℂ) • L) 1)) z) =
      fun s : ℝ ↦ fieldTerm P.setting.hG E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites X)) (C.emb ((C.cells (n + 1) hn).centre z)) ((s : ℂ) • formProjL C.seqDom P.setting.hG A) := funext fun s ↦ by
    refine Eq.trans ?_ (fieldTerm_congr_of_eqOn P.setting.hG E.toTermFamily _ _ (hBA s))
    exact ((E.fieldTerm_toTermFamily hX z _).trans (by rw [hBL])).symm
  obtain ⟨y, hy, hyX⟩ := exists_levelPoint_mem_polDomains hX hz
  have ha : AnalyticAt ℂ (fieldTerm P.setting.hG E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites X)) (C.emb ((C.cells (n + 1) hn).centre z))) 0 :=
    (congrArg (fun w ↦ AnalyticAt ℂ (fieldTerm P.setting.hG E.toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites X)) w) 0) hy).mpr (h.analyticAt_zero hρ₀ hyX)
  rw [key]
  exact iteratedDeriv_two_line ha _

/-- **A term of a cell is carried to the cell at the origin** by the translations of the grid. -/
theorem RegularFamily.IsRegular.iteratedDeriv_two_translate [CompactSpace G.carrier] [ConnectedSpace G.carrier] {E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)} {P₀ : DerivedConstants P.setting.hG C.L} {α₀ α₁ E₁ κ : ℝ} (hE : E.IsRegular G (fun X ↦ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) E₁ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hCL : 28 ≤ C.L) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) {X : Finset (C.pi (n + 1) hn).Idx} (hX : X ∈ Cubes.domains (C.pi (n + 1) hn).num) (hXf : FitsHalfTorus ((C.pi (n + 1) hn).unionSites X)) {z z' : (C.cells (n + 1) hn).Idx}
    (hz : z ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites X)) (b : (C.pi (n + 1) hn).Idx) (hz' : (C.cells (n + 1) hn).centre z' = (C.pi (n + 1) hn).centre b + (C.cells (n + 1) hn).centre z) (x₀ : Site C.size) {F : Fin 4 → Fin 4 → Mat} (hF : ∀ κ' ν, F κ' ν ∈ G.lie) :
    iteratedDeriv 2 (fun s : ℝ ↦ E (b +ᵥ X) (PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites (b +ᵥ X)) (expMul (C.spacing 0 : ℂ) ((s : ℂ) • constCurvatureForm (C.spacing 0) x₀ F) 1)) z') 0 =
      iteratedDeriv 2 (fun s : ℝ ↦ E X (PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites X) (expMul (C.spacing 0 : ℂ) ((s : ℂ) • constCurvatureForm (C.spacing 0) (x₀ - (C.pi (n + 1) hn).centre b) F) 1)) z) 0 := by
  have hl : ∀ x₀ : Site C.size, ∀ s : ℝ, ∀ μ x, ((s : ℂ) • constCurvatureForm (C.spacing 0) x₀ F) μ x ∈ G.lie := fun x₀ s μ x ↦ G.smul_mem_lie (constCurvatureForm_mem_lie P.setting.hG hF μ x) s
  have hev : ∀ (x₀ : Site C.size) (Y : Finset (Site C.size)), ∀ᶠ s : ℝ in 𝓝 0, PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG Y (expMul (C.spacing 0 : ℂ) ((s : ℂ) • constCurvatureForm (C.spacing 0) x₀ F) 1) ∈ pairSpace P (n + 1) Y α₀ α₁ α₀ := fun x₀ Y ↦ by
    have ht : Tendsto (fun s : ℝ ↦ (s : ℂ) • constCurvatureForm (C.spacing 0) x₀ F) (𝓝 0) (𝓝 0) :=
      (Complex.continuous_ofReal.smul continuous_const).tendsto' 0 0 (by simp)
    filter_upwards [ht.eventually (eventually_ofCurrent_expMul_mem_pairSpace hP₀ hP hCL hn Y hα₀ hα₁)] with s hs
    exact hs fun μ x ↦ G.lie_subset_lieC (hl x₀ s μ x)
  refine Filter.EventuallyEq.iteratedDeriv_eq 2 ?_
  filter_upwards [hev x₀ ((C.pi (n + 1) hn).unionSites (b +ᵥ X)), hev (x₀ - (C.pi (n + 1) hn).centre b) ((C.pi (n + 1) hn).unionSites X)] with s h1 h2
  have h3 : AverageHolo.act (LatticeSymm.translation ((C.pi (n + 1) hn).centre b))⁻¹.bond (expMul (C.spacing 0 : ℂ) ((s : ℂ) • constCurvatureForm (C.spacing 0) (x₀ - (C.pi (n + 1) hn).centre b) F) 1) =
      expMul (C.spacing 0 : ℂ) ((s : ℂ) • constCurvatureForm (C.spacing 0) x₀ F) 1 := by
    rw [LatticeSymm.translation_inv, LatticeSymm.act_translation, neg_neg]
    funext μ x
    simp only [StraightExtension.translate, expMul, Pi.smul_apply, constCurvatureForm_sub, Pi.one_apply]
  have h4 := hE.apply_gauge_translate (C.spacing 0 : ℂ) P.setting.hG (isGField_expMul_one (C.spacing 0) (hl (x₀ - (C.pi (n + 1) hn).centre b) s)) hX hXf b hz hz' (w := fun _ ↦ 1) (fun _ ↦ G.carrier.one_mem) h2 (by rw [h3]; exact h1)
  rw [h3, cfg_gauge_one] at h4
  exact h4

end Cell

/-- **The energy of a cell by the terms of the cell at the origin** (Core, the proof of `lem:cell-energy`): the energy of the affine field about the site `x₀` of the cell `b` is at most the sum of the second derivatives of the terms of the cell at the origin at the affine field with the cut-off about `x₀ - c`, `c` the centre of `b`, up to an error which is exponentially small in the number `D` of the cubes between the cell and the seam of the torus. -/
theorem exists_norm_cellEnergy_le_origin [CompactSpace G.carrier] [ConnectedSpace G.carrier] : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {C : CubeSystem} {P : PairSpaceParams N C G} {n : ℕ} {hn : n + 1 ≤ C.k} {P₀ : DerivedConstants P.setting.hG C.L} (E : RegularFamily N (C.pi (n + 1) hn) (C.cells (n + 1) hn)) {β α₀ α₁ ρ₀ E₀ E₁ κ : ℝ},
    P₀.Good → P.setting.consts.SameNumbers P₀ → 28 ≤ C.L → 0 < α₀ → 0 < α₁ → (E.subAction β).IsRegular G (fun X ↦ pairSpace P (n + 1) ((C.pi (n + 1) hn).unionSites X) α₀ α₁ α₀) E₁ κ → HasFieldBounds P.setting.pair hn (E.subAction β).toTermFamily ρ₀ E₀ κ → 0 < ρ₀ → 0 ≤ E₀ → kappaC + 1 ≤ κ →
      32 * C.M ≤ nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) → ∀ {D : ℕ}, (D + 2) * (C.pi (n + 1) hn).side ≤ C.size / 4 → 2 * (2 * ((D + 2) * (C.pi (n + 1) hn).side) + 1) < C.size →
      ∀ (b : (C.pi (n + 1) hn).Idx), ∀ x₀ ∈ (C.pi (n + 1) hn).sites b, ∀ {F : Fin 4 → Fin 4 → Mat} {f : ℝ}, (∀ κ' ν, F κ' ν ∈ G.lie) → (∀ κ' ν, ‖F κ' ν‖ ≤ f) →
        (∀ i, |relCoord ((x₀ - (C.pi (n + 1) hn).centre b).cast C.size_eq_N0) i| ≤ 1 / 16) ∧
        ‖E.cellEnergy (C.spacing 0) P.setting.hG β (siteBox ((C.pi (n + 1) hn).centre b) (C.size / 4)) ((C.pi (n + 1) hn).sites b) x₀ F‖ ≤
          ‖∑ p ∈ (C.pi (n + 1) hn).cellTerms (C.cells (n + 1) hn) 0 (C.size / 4), iteratedFDeriv ℂ 2 (fieldTerm P.setting.hG (E.subAction β).toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (C.emb ((C.cells (n + 1) hn).centre p.1))) 0
              ![formProjL C.seqDom P.setting.hG (cutoffAffineField (a0 C.seqDom) ((x₀ - (C.pi (n + 1) hn).centre b).cast C.size_eq_N0) F), formProjL C.seqDom P.setting.hG (cutoffAffineField (a0 C.seqDom) ((x₀ - (C.pi (n + 1) hn).centre b).cast C.size_eq_N0) F)]‖ +
            C₂ * (E₀ / ρ₀ ^ 2) * (C.M : ℝ) ^ 4 * Real.exp (-D) * (sp C.seqDom.L C.seqDom.k (n + 1) ^ 2 * nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) * f) ^ 2 := by
  classical
  obtain ⟨Cx, hCx, hxn⟩ := exists_xNormF_cutoffAffineField_le (N := N)
  refine ⟨144 * Cx ^ 2 * PolymerGrid.D7, mul_pos (by positivity) PolymerGrid.D7_pos, ?_⟩
  intro C P n hn P₀ E β α₀ α₁ ρ₀ E₀ E₁ κ hP₀ hP hCL hα₀ hα₁ hE h hρ₀ hE₀ hκ hM D hD hD' b x₀ hx₀ F f hFl hF
  have hM1 : 1 ≤ C.M := Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos C.eM).ne'
  have hnn : 32 ≤ nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) := (Nat.mul_le_mul_left 32 hM1).trans hM
  have hside : 32 * (C.pi (n + 1) hn).side ≤ C.size := by
    have h4 := N0_eq_mul_nn C.seqDom hn
    rw [C.pi_side, C.size_eq_N0, h4]
    calc 32 * (C.M * C.L ^ (n + 1)) = C.L ^ (n + 1) * (32 * C.M) := by ring
      _ ≤ C.L ^ (n + 1) * nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) := Nat.mul_le_mul_left _ hM
  have hs1 : 1 ≤ (C.pi (n + 1) hn).side := (C.pi (n + 1) hn).side_pos
  have hsize : 16 ≤ C.size := by omega
  obtain ⟨c, hc⟩ : ∃ c, c = (C.pi (n + 1) hn).centre b := ⟨_, rfl⟩
  have ha0 : a0 C.seqDom = C.spacing 0 := Complex.ofReal_injective C.aC_seqDom
  have hx₀' : ∀ i, |relCoord ((x₀ - c).cast C.size_eq_N0) i| ≤ 1 / 16 := fun i ↦ by
    have hn0 : (0 : ℝ) < C.size := by exact_mod_cast (by omega : 0 < C.size)
    have h1 : Blocks.dinf x₀ c ≤ ((C.pi (n + 1) hn).side - 1) / 2 := by rw [hc]; exact mem_siteBox.1 hx₀
    have h3 : ((x₀ - c) i).valMinAbs.natAbs ≤ ((C.pi (n + 1) hn).side - 1) / 2 := (Blocks.cd_le_dinf x₀ c i).trans h1
    have h4 : 16 * |((x₀ - c) i).valMinAbs| ≤ C.size := by
      rw [Int.abs_eq_natAbs]
      omega
    have h5 : 16 * |(((x₀ - c) i).valMinAbs : ℝ)| ≤ C.size := by exact_mod_cast h4
    rw [relCoord_cast, relCoord, abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    linarith only [h5]
  rw [← hc]
  refine ⟨hx₀', ?_⟩
  -- the fields
  obtain ⟨A₀, hA₀⟩ : ∃ A₀, A₀ = cutoffAffineField (a0 C.seqDom) ((x₀ - c).cast C.size_eq_N0) F := ⟨_, rfl⟩
  obtain ⟨Ab, hAb⟩ : ∃ Ab : Form1 N (SequenceAverages.N0 C.seqDom), Ab = fun ν x ↦ cutoffAffineField (a0 C.seqDom) ((x₀ - c).cast C.size_eq_N0) F ν (x - c.cast C.size_eq_N0) := ⟨_, rfl⟩
  have hLl : ∀ x₀ : Site C.size, ∀ μ x, constCurvatureForm (C.spacing 0) x₀ F μ x ∈ G.lieC := fun x₀ μ x ↦ G.lie_subset_lieC (constCurvatureForm_mem_lie P.setting.hG hFl μ x)
  have hAbl : ∀ μ x, Ab μ x ∈ G.lieC := fun μ x ↦ by
    rw [hAb]
    exact G.lie_subset_lieC (cutoffAffineField_mem_lie P.setting.hG _ _ hFl μ _)
  -- the pairs of a point of the cell and a domain in the box
  obtain ⟨T, hT⟩ : ∃ T : Finset ((C.cells (n + 1) hn).Idx × Finset (C.pi (n + 1) hn).Idx), T = ((C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).sites b) ×ˢ Cubes.domains (C.pi (n + 1) hn).num).filter fun p : (C.cells (n + 1) hn).Idx × Finset (C.pi (n + 1) hn).Idx ↦ p.1 ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites p.2) ∧ (C.pi (n + 1) hn).unionSites p.2 ⊆ siteBox c (C.size / 4) := ⟨_, rfl⟩
  have hTm : ∀ p, p ∈ T ↔ p.2 ∈ Cubes.domains (C.pi (n + 1) hn).num ∧ p.1 ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).unionSites p.2) ∧ p.1 ∈ (C.cells (n + 1) hn).pointsIn ((C.pi (n + 1) hn).sites b) ∧ (C.pi (n + 1) hn).unionSites p.2 ⊆ siteBox c (C.size / 4) := fun p ↦ by
    rw [hT, mem_filter, mem_product]
    tauto
  obtain ⟨g, hg⟩ : ∃ g : (C.cells (n + 1) hn).Idx × Finset (C.pi (n + 1) hn).Idx → Site C.size → ℝ → ℂ, g = fun (p : (C.cells (n + 1) hn).Idx × Finset (C.pi (n + 1) hn).Idx) (x₀ : Site C.size) (s : ℝ) ↦ E.subAction β p.2 (PairOn.ofCurrent (C.spacing 0 : ℂ) P.setting.hG ((C.pi (n + 1) hn).unionSites p.2) (expMul (C.spacing 0 : ℂ) ((s : ℂ) • constCurvatureForm (C.spacing 0) x₀ F) 1)) p.1 := ⟨_, rfl⟩
  have henergy : E.cellEnergy (C.spacing 0) P.setting.hG β (siteBox c (C.size / 4)) ((C.pi (n + 1) hn).sites b) x₀ F = iteratedDeriv 2 (fun s ↦ ∑ p ∈ T, g p x₀ s) 0 := by
    refine congrArg (fun φ ↦ iteratedDeriv 2 φ (0 : ℝ)) (funext fun s ↦ ?_)
    rw [hc, E.cellSum_siteBox_eq_sum_sumIn (Nat.le_of_dvd hs1 (CubeSystem.cells_side_dvd_pi hn)) (by omega), hT, sum_filter, sum_product, hc, hg]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [RegularFamily.sumIn, sum_filter]
  have hterm : ∀ p ∈ T, ContDiffAt ℝ 2 (g p x₀) 0 ∧ iteratedDeriv 2 (g p x₀) 0 = iteratedFDeriv ℂ 2 (fieldTerm P.setting.hG (E.subAction β).toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (C.emb ((C.cells (n + 1) hn).centre p.1))) 0 ![formProjL C.seqDom P.setting.hG Ab, formProjL C.seqDom P.setting.hG Ab] := fun p hp ↦ by
    obtain ⟨h1, h2, -, h4⟩ := (hTm p).1 hp
    rw [hg]
    refine (E.subAction β).iteratedDeriv_two_term h hρ₀ h1 h2 (hLl x₀) fun ν x hx s hs ↦ ?_
    rw [hAb, ha0]
    exact cutoffAffineField_cast_eq C.size_eq_N0 hsize _ x₀ c F ν (mem_siteBox.1 (h4 hx)) hs
  have hsub : (C.pi (n + 1) hn).cellTerms (C.cells (n + 1) hn) b (C.size / 4) ⊆ T := fun p hp ↦ by
    obtain ⟨h1, h2, h3, h4, -⟩ := CubeGrid.mem_cellTerms.1 hp
    exact (hTm p).2 ⟨h1, h2, h3, hc ▸ h4⟩
  rw [henergy, (iteratedDeriv_two_sum T fun p hp ↦ (hterm p hp).1).2, ← sum_sdiff hsub, add_comm]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq (congrArg norm ?_)) ?_)
  · -- the cell is carried to the origin
    have ht := centre_gridPoint (hn := hn) b
    have h0 : (C.pi (n + 1) hn).cellTerms (C.cells (n + 1) hn) b (C.size / 4) = (C.pi (n + 1) hn).cellTerms (C.cells (n + 1) hn) (b + 0) (C.size / 4) := by rw [add_zero]
    rw [h0]
    refine (sum_equiv ((Equiv.addLeft (gridPoint hn b)).prodCongr (AddAction.toPerm b)) (fun p ↦ (CubeGrid.vadd_mem_cellTerms ht (p := p)).symm) fun p hp ↦ ?_).symm
    obtain ⟨h1, h2, -, h4, h5⟩ := CubeGrid.mem_cellTerms.1 hp
    have h6 := ((E.subAction β).iteratedDeriv_two_term h hρ₀ h1 h2 (hLl (x₀ - c)) (A := A₀) fun ν x hx s hs ↦ ?_).2
    · rw [← hA₀, ← h6, hg, hc]
      exact (hE.iteratedDeriv_two_translate hP₀ hP hCL hα₀ hα₁ h1 h5 h2 b (z' := gridPoint hn b + p.1) (by rw [CubeGrid.centre_add, ht]) x₀ hFl).symm
    · have h7 := cutoffAffineField_cast_eq C.size_eq_N0 hsize (C.spacing 0) (x₀ - c) 0 F ν (x := x) (s := s) (by
        have h8 := mem_siteBox.1 (h4 hx)
        rwa [show (C.pi (n + 1) hn).centre 0 = 0 from funext fun _ ↦ blockCtr_zero] at h8) hs
      rw [hA₀, ha0, ← h7, sub_zero, show (0 : Site C.size).cast C.size_eq_N0 = 0 from Site.cast_zero _, sub_zero]
  · -- the domains which do not fit into half the torus
    obtain ⟨a, ha⟩ : ∃ a, a = Cx * (sp C.seqDom.L C.seqDom.k (n + 1) ^ 2 * nn (hS C.seqDom) C.seqDom.mT C.seqDom.k (n + 1) * f) := ⟨_, rfl⟩
    have hrest : ∀ p ∈ T \ (C.pi (n + 1) hn).cellTerms (C.cells (n + 1) hn) b (C.size / 4), ‖iteratedDeriv 2 (g p x₀) 0‖ ≤ E₀ * (12 / ρ₀) ^ 2 * a ^ 2 * Real.exp (-D) * Real.exp (-((κ - 1) * (C.pi (n + 1) hn).linSize p.2)) := fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := mem_sdiff.1 hp
      obtain ⟨h1, h2, h3, h4⟩ := (hTm p).1 hp1
      have hlin := CubeGrid.lt_linSize_of_notMem_cellTerms hD hD' h1 h2 h3 hp2
      obtain ⟨y, hy, hyX⟩ := exists_levelPoint_mem_polDomains h1 h2
      have h5 := h.norm_secondForm_le hρ₀ hyX hAbl hAbl
      have h6 : linearSize C.seqDom (n + 1) (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) = (C.pi (n + 1) hn).linSize p.2 := C.pairSeq.linearSize_toTorus_unionSites hn (Or.inr (Cubes.mem_domains.1 h1))
      have h7 : xNormF C.seqDom (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (n + 1) P.setting.pair.βd Ab ≤ a := by
        rw [hAb, ha]
        exact hxn _ hn hnn P.setting.pair.βd_pos P.setting.pair.βd_lt_one hx₀' _ hF
      have h8 := xNormF_nonneg C.seqDom (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (n + 1) P.setting.pair.βd Ab
      have h9 : Real.exp (-κ * (C.pi (n + 1) hn).linSize p.2) ≤ Real.exp (-D) * Real.exp (-((κ - 1) * (C.pi (n + 1) hn).linSize p.2)) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith only [hlin]
      rw [(hterm p hp1).2]
      refine ((le_of_eq (congrArg (fun w ↦ ‖iteratedFDeriv ℂ 2 (fieldTerm P.setting.hG (E.subAction β).toTermFamily (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) w) 0 ![formProjL C.seqDom P.setting.hG Ab, formProjL C.seqDom P.setting.hG Ab]‖) hy)).trans h5).trans ?_
      rw [h6]
      calc E₀ * Real.exp (-κ * (C.pi (n + 1) hn).linSize p.2) * (12 / ρ₀) ^ 2 * (xNormF C.seqDom (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (n + 1) P.setting.pair.βd Ab * xNormF C.seqDom (C.toTorus ((C.pi (n + 1) hn).unionSites p.2)) (n + 1) P.setting.pair.βd Ab)
          ≤ E₀ * (Real.exp (-D) * Real.exp (-((κ - 1) * (C.pi (n + 1) hn).linSize p.2))) * (12 / ρ₀) ^ 2 * (a * a) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9 hE₀) (by positivity)) (mul_le_mul h7 h7 h8 (h8.trans h7)) (mul_nonneg h8 h8) (by positivity)
        _ = E₀ * (12 / ρ₀) ^ 2 * a ^ 2 * Real.exp (-D) * Real.exp (-((κ - 1) * (C.pi (n + 1) hn).linSize p.2)) := by ring
    refine (norm_sum_le_of_le _ hrest).trans ?_
    rw [← mul_sum]
    have h10 := sum_cellPairs_exp_le hn (κ := κ - 1) (by linarith only [hκ]) (b := b) (T := T \ (C.pi (n + 1) hn).cellTerms (C.cells (n + 1) hn) b (C.size / 4)) fun p hp ↦ by
      obtain ⟨h1, h2, h3, -⟩ := (hTm p).1 (mem_sdiff.1 hp).1
      exact ⟨h1, h2, h3⟩
    refine (mul_le_mul_of_nonneg_left h10 (by positivity)).trans_eq ?_
    rw [ha]
    ring

end CoreLean.WilsonLoop

end
