module

public import CoreLean.PairManifoldHolo
public import CoreLean.WilsonLoop.Core.ChangeOfBaseForms
public import CoreLean.WilsonLoop.Core.RegularAverages
public import CoreLean.WilsonLoop.Core.ResponseDecay
public import CoreLean.WilsonLoop.Core.Scales
public import CoreLean.WilsonLoop.Core.SingleLayerHolder
public import CoreLean.WilsonLoop.Core.TwoRunFields
import CoreLean.WilsonLoop.Core.TwoRunFineBase

/-!
# The averages of the source forms in the Hölder norms of two runs

The map `Π(K, ψ, p) = (Q^{(2)}_1K, Q'_1ψ, 𝓛ᵀp)` of Supplement `eq:divergence-source-map` takes the
sources of run B to those of run A.  In the torus setting, where all sites of run A have the scale
`n` and those of run B the scale `n + 1`, the Hölder norms of `Q^{(2)}_1K` and `Q'_1ψ` on a set
`Y_A`, with the transports of `Ũ = M(U)`, are at most a multiple of those of `K` and `ψ` on a set
`Y_B` which contains the points within `5a_n` of `Y_A`, with the transports of `U`.

The estimate at a pair of sites is Supplement `lem:regular-averages`(i)
(`IsRegularAverage.holderBoundOn_Q2step`, `IsRegularAverage.holderBoundOn_QpStep`), applied on the
neighbourhood of radius `a_n + 2a_0` of the first site.  `Core/SingleLayerHolder.lean` compares its
bounds with the norms.

## Main statements

* `SeqDom.IsLocalShift.retainedTripleSetHolder_average_le`: the common step of the two averages.
* `SeqDom.IsLocalShift.exists_curvature_bound`: the bound `c` of the curvature for the averages.
* `SeqDom.IsLocalShift.exists_holder_sourceMap_le`: the bounds of `Q^{(2)}_1K` and `Q'_1ψ`.

## Implementation notes

* **The margin.**  `Y_A` is any set, and a shortest path between two of its points may leave it.
  The averages near the path read the curvature of `U` within `5a_n` of `Y_A`.
* **The scale `n = 0`.**  An enlarged block of run A is then one site, and only the values enter.

## References

* Supplement `eq:divergence-source-map`, `eq:two-form-average`, `lem:regular-averages`(i),
  `lem:curl-average`, `lem:average-square`; used for `prop:two-run-parameter-fields` and
  `prop:two-run-gradients`.
* Core `eq:block-average`, `def:divergence-kinds`(iv).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.PairTerms

open Lattices SeqDom LatticePaths

/-- A site is in the finite set `finFine S Z` if and only if its point is in `Z`. -/
@[simp]
theorem mem_finFine {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))}
    {x : Site (SequenceAverages.N0 S)} : x ∈ finFine S Z ↔ S.ef x ∈ Z := by
  simp [finFine, RetainedSmallField.fineSet]

end CoreLean.PairTerms

namespace CoreLean.Lattices.SeqDom.IsLocalShift

open SequenceAverages MultiscaleAverages SequenceOperators WalkLocal WilsonLoop BlockHolonomies
  LatticePaths RelativeAverage

variable {A : SeqDom} (sh : A.IsLocalShift) {n : ℕ}

local notation "Coarse" => nn (hS A) A.mT (A.k + 1) 1
local notation "Fine" => SequenceAverages.N0 sh.fine
local notation "toA" => nn_succ_succ (hS A) A.mT A.k 0

/-! ### The two lattices in the torus setting -/

/-- `a_0 = L a_{-1}`. -/
theorem a0_eq_mul_a0_fine : a0 A = A.L * a0 sh.fine := by
  have h := A.sp_shift 0
  simp only [sp, pow_zero, one_mul, pow_one, zero_add] at h
  exact h.symm

/-- **The scale of the sites of run B in the torus setting**: if run A has the single layer `n` and
`Ω^B_1 = 𝕋`, all sites of run B have the scale `n + 1`. -/
theorem sc_fine_eq (hE : sh.E = Set.univ) (hΩ : A.Ω n = Set.univ) (hΩ' : A.Ω (n + 1) = ∅)
    (x : Site Fine) : sh.fine.toDomSeq.sc x = n + 1 := by
  refine sc_eq_of_single_layer ?_ ?_ x
  · rcases n.eq_zero_or_pos with rfl | hn
    · exact hE
    · rwa [sh.fine_Ω_succ hn]
  · rwa [sh.fine_Ω_succ n.succ_pos]

variable {YA YB : Set (Tor (ellT A.L A.mT))}

/-- The distance of a site of run B from a site of run A. -/
theorem dist_fine_ef_ef_cast (x : Site Fine) (y : Site Coarse) :
    dist (sh.fine.ef x) (A.ef (y.cast toA)) =
      Blocks.dinf x (up (hS A) A.mT (A.k + 1) 0 y) * a0 sh.fine := by
  rw [sh.dist_fine_ef_ef, fineBase_cast]

/-- A box of radius `jL/m` in fine steps has radius at most `j a₀/m` on the torus
(Supplement `def:two-run-step`, for `m > 0`). Clearing denominators also handles half cells. -/
theorem mul_dist_fine_ef_le_of_mul_dinf_up_le {m j : ℕ} {y : Site Coarse} {z : Site Fine}
    (hz : m * Blocks.dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ j * (2 * hS A + 1)) :
    m * dist (sh.fine.ef z) (A.ef (y.cast toA)) ≤ j * a0 A := by
  rw [sh.dist_fine_ef_ef_cast, sh.a0_eq_mul_a0_fine, ← mul_assoc, ← mul_assoc]
  rw [← L_eq A] at hz
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (a0_pos sh.fine).le

/-- In Supplement `def:two-run-step`, a box of radius `jL` fine steps about a site of run A
has radius at most `j a₀` in the torus. This holds for any local shift. -/
theorem dist_fine_ef_le_of_dinf_up_le {j : ℕ} {y : Site Coarse} {z : Site Fine}
    (hz : Blocks.dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ j * (2 * hS A + 1)) :
    dist (sh.fine.ef z) (A.ef (y.cast toA)) ≤ j * a0 A := by
  simpa only [Nat.cast_one, one_mul] using
    sh.mul_dist_fine_ef_le_of_mul_dinf_up_le (m := 1) ((one_mul _).trans_le hz)

/-- A site of run B within `5L^{n+1}` steps from a site of `Y_A` lies in `Y_B`. -/
theorem ef_mem_of_dinf_up_le (hY : ∀ x ∈ YA, ∀ z, dist z x ≤ 5 * sp A.L A.k n → z ∈ YB)
    {y : Site Coarse} (hy : A.ef (y.cast toA) ∈ YA) {x : Site Fine}
    (hx : Blocks.dinf x (up (hS A) A.mT (A.k + 1) 0 y) ≤ 5 * A.L ^ (n + 1)) :
    sh.fine.ef x ∈ YB := by
  refine hY _ hy _ ?_
  rw [sh.dist_fine_ef_ef_cast, ← A.sp_shift n]
  have h : (Blocks.dinf x (up (hS A) A.mT (A.k + 1) 0 y) : ℝ) ≤ 5 * (A.L : ℝ) ^ (n + 1) := by
    exact_mod_cast hx
  exact (mul_le_mul_of_nonneg_right h (a0_pos sh.fine).le).trans_eq (mul_assoc _ _ _)

/-- The sites of run B which the averages at a site of `Y_A` read lie in `Y_B`. -/
theorem ef_ofs_up_mem (hY : ∀ x ∈ YA, ∀ z, dist z x ≤ 5 * sp A.L A.k n → z ∈ YB)
    {y : Site Coarse} (hy : A.ef (y.cast toA) ∈ YA) {v : Fin 4 → ℤ}
    (hv : ∀ κ, (v κ).natAbs ≤ 3 * (2 * hS A + 1)) :
    sh.fine.ef (ofs (up (hS A) A.mT (A.k + 1) 0 y) v) ∈ YB := by
  refine sh.ef_mem_of_dinf_up_le hY hy
    ((GridMaps.dinf_ofs_self_le _ (B := 3 * A.L) fun κ ↦ ?_).trans
    (Nat.mul_le_mul (by norm_num) (Nat.le_self_pow n.succ_ne_zero _)))
  have := hv κ
  rw [← L_eq A] at this
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

/-- The sites of run B which the averages near a pair of `Y_A` read, for `n ≥ 1`: those at `6L`
steps from a site within `L^n + 2` steps of a site of `Y_A`. -/
theorem ef_mem_of_mem_siteNbhd (hn : 0 < n)
    (hY : ∀ x ∈ YA, ∀ z, dist z x ≤ 5 * sp A.L A.k n → z ∈ YB) {y z : Site Coarse}
    (hy : A.ef (y.cast toA) ∈ YA) (hz : z ∈ siteNbhd {y} (A.L ^ n + 2)) {x : Site Fine}
    (hx : Blocks.dinf x (up (hS A) A.mT (A.k + 1) 0 z) ≤ 6 * (2 * hS A + 1)) :
    sh.fine.ef x ∈ YB := by
  refine hY _ hy _ ((dist_triangle _ (A.ef (z.cast toA)) _).trans ?_)
  have hzy : Blocks.dinf z y ≤ A.L ^ n + 2 := by simpa using hz
  have h₁ : (Blocks.dinf x (up (hS A) A.mT (A.k + 1) 0 z) : ℝ) ≤ 6 * A.L := by
    rw [← L_eq A] at hx
    exact_mod_cast hx
  have h₂ : (Blocks.dinf z y : ℝ) ≤ (A.L : ℝ) ^ n + 2 := by exact_mod_cast hzy
  have h₃ : (3 : ℝ) ≤ (A.L : ℝ) ^ n := by
    exact_mod_cast A.three_le_L.trans (Nat.le_self_pow hn.ne' _)
  have ha := a0_pos A
  rw [sh.dist_fine_ef_ef_cast, dist_eq_norm, GridMaps.norm_ef_sub, Blocks.dinf_cast]
  calc _ ≤ 6 * A.L * a0 sh.fine + ((A.L : ℝ) ^ n + 2) * a0 A := by
        gcongr
        exact (a0_pos sh.fine).le
    _ = ((A.L : ℝ) ^ n + 8) * a0 A := by rw [sh.a0_eq_mul_a0_fine]; ring
    _ ≤ 5 * (A.L : ℝ) ^ n * a0 A := by gcongr; linarith
    _ = 5 * sp A.L A.k n := mul_assoc _ _ _

/-- The bound `α (a_{-1}/a_n)²` of the plaquettes of run B in steps of the lattice:
`α / L^{2(n+1)}`. -/
theorem curvature_eq (α : ℝ) :
    α * (a0 sh.fine / sp A.L A.k n) ^ 2 = α / ((A.L : ℝ) ^ (n + 1)) ^ 2 := by
  have ha := (a0_pos sh.fine).ne'
  rw [← A.sp_shift n, show sp A.L (A.k + 1) (n + 1) = (A.L : ℝ) ^ (n + 1) * a0 sh.fine from rfl,
    div_mul_cancel_right₀ ha, inv_pow, div_eq_mul_inv]

/-! ### The averages -/

section Average

variable {N : ℕ} {G : GaugeGroup N} {U : Config N (SequenceAverages.N0 sh.fine)}
  {α β β₀ σ : ℝ}

local notation "avg[" U "]" => Mcfg (hS A) A.mT (A.k + 1) (fun _ ↦ True)
  (fun W ↦ LogM (W : Matrix (Fin _) (Fin _) ℂ)) 0 U

/-- **The neighbourhood of a site of `Y_A` is a set of regular averages**, for `n ≥ 1`: on the sites
of run A within `L^n + 2` steps of a site of `Y_A`, the configuration `Ũ` is the average of `U`,
whose plaquettes are small on `Y_B`. -/
theorem isRegularAverage_siteNbhd (hU : LatticeKappa.IsGField G U) (hα : 0 ≤ α) (hn : 0 < n)
    (hY : ∀ x ∈ YA, ∀ z, dist z x ≤ 5 * sp A.L A.k n → z ∈ YB)
    (hP : PlaqBoundHS U (sh.fine.ef ⁻¹' YB) (α / ((A.L : ℝ) ^ (n + 1)) ^ 2)) {y : Site Coarse}
    (hy : A.ef (y.cast toA) ∈ YA) :
    IsRegularAverage (h := hS A) (m := A.mT) (k := A.k + 1) (j := 0) G U avg[U]
      (siteNbhd {y} (A.L ^ n + 2)) (PairTerms.finFine sh.fine YB)
      (α / ((A.L : ℝ) ^ (n + 1)) ^ 2) where
  isGField := hU
  nonneg := by positivity
  plaq_le := hP.mono (fun _ hx ↦ PairTerms.mem_finFine.1 hx) le_rfl
  collar z hz x hx := PairTerms.mem_finFine.2 (sh.ef_mem_of_mem_siteNbhd hn hY hy hz hx)
  avg_eq κ z _ _ := Mcfg_apply_eq_avgM_of_loopsIn (fun _ _ _ ↦ trivial) fun _ _ ↦ rfl

/-- **The Hölder norm of an average, in the norm of run B**: the common step for the averages of
`0`- and `2`-forms.  Let the functions `g_i` on the lattice of run A be averages of `f_i`, which do
not increase the supremum (`hval`) and which satisfy the Hölder bound of `lem:regular-averages`(i)
(`hhol`).  Then `‖g‖_β ≤ (3 + C) ‖f‖_{β₀}`, `C = averageConst N h`. -/
theorem retainedTripleSetHolder_average_le (hU : LatticeKappa.IsGField G U) (hα : 0 ≤ α)
    (hα₁ : α ≤ 1) (hA : ∀ x, A.toDomSeq.sc x = n) (hB : ∀ x, sh.fine.toDomSeq.sc x = n + 1)
    (hY : ∀ x ∈ YA, ∀ z, dist z x ≤ 5 * sp A.L A.k n → z ∈ YB)
    (hP : PlaqBoundHS U (sh.fine.ef ⁻¹' YB) (α / ((A.L : ℝ) ^ (n + 1)) ^ 2)) (hβ : β ≤ β₀)
    {ι : Type} [Finite ι] {cell : ι → Set (Fin 4 → ℤ)}
    (hcell : ∀ i, ∀ v ∈ cell i, ∀ κ, v κ ∈ Set.Icc 0 2)
    {f : ι → Form0 N Fine} {g : ι → Form0 N Coarse}
    (hval : ∀ i M, (∀ x, sh.fine.ef x ∈ YB → ‖f i x‖ ≤ M) →
      ∀ y : Site Coarse, A.ef (y.cast toA) ∈ YA → ‖g i y‖ ≤ M)
    (hhol : ∀ X Y c M,
      IsRegularAverage (h := hS A) (m := A.mT) (k := A.k + 1) (j := 0) G U avg[U] X Y
        (α / ((A.L : ℝ) ^ (n + 1)) ^ 2) →
      HolderBoundOn U Y Y ((2 * hS A + 1) * A.L ^ n) cell f c β₀ → (∀ i, ∀ x ∈ Y, ‖f i x‖ ≤ M) →
      HolderBoundOn avg[U] X X (A.L ^ n) cell g
        (c + averageConst N (hS A) * (A.L ^ n : ℕ) * (α / ((A.L : ℝ) ^ (n + 1)) ^ 2) * M) β₀) :
    retainedTripleSetHolder (S := A) YA (sh.averageMap U) (fun _ ↦ 1) β σ
        (fun i ↦ Form0.castₗ toA (g i)) ≤
      (3 + averageConst N (hS A)) *
        retainedTripleSetHolder (S := sh.fine) YB U (fun _ ↦ 1) β₀ σ f := by
  set H := retainedTripleSetHolder (S := sh.fine) YB U (fun _ ↦ 1) β₀ σ f with hH
  set C := averageConst N (hS A)
  have hC : 0 ≤ C := averageConst_nonneg _ _
  have hL : (1 : ℝ) ≤ A.L := by exact_mod_cast A.Lpos
  have hs : (1 : ℝ) ≤ (A.L : ℝ) ^ n := one_le_pow₀ hL
  -- the unit of the layer is the same for the two runs
  have hunit : a0 A * (A.L : ℝ) ^ n = a0 sh.fine * (A.L : ℝ) ^ (n + 1) := by
    rw [sh.a0_eq_mul_a0_fine]
    ring
  set P := (a0 A * (A.L : ℝ) ^ n) ^ (-σ) with hPdef
  have hP₀ : 0 < P := Real.rpow_pos_of_pos (mul_pos (a0_pos A) (by positivity)) _
  have hH₀ : 0 ≤ H := retainedTripleSetHolder_nonneg fun _ ↦ zero_le_one
  have hf (i : ι) (x : Site Fine) (hx : sh.fine.ef x ∈ YB) : ‖f i x‖ ≤ H / P := by
    rw [le_div_iff₀' hP₀, hPdef, hunit]
    exact mul_norm_apply_le_retainedTripleSetHolder (S := sh.fine) hB i hx
  have hM : 0 ≤ H / P := by positivity
  have hsω : ((A.L ^ n : ℕ) : ℝ) * (α / ((A.L : ℝ) ^ (n + 1)) ^ 2) ≤ 1 := by
    have h₁ : (A.L : ℝ) ^ n ≤ (A.L : ℝ) ^ (n + 1) := pow_le_pow_right₀ hL n.le_succ
    rw [Nat.cast_pow, ← mul_div_assoc, div_le_one (by positivity)]
    calc (A.L : ℝ) ^ n * α ≤ (A.L : ℝ) ^ (n + 1) * 1 := by gcongr
      _ ≤ ((A.L : ℝ) ^ (n + 1)) ^ 2 := by
        rw [mul_one]
        exact le_self_pow₀ (one_le_pow₀ hL) two_ne_zero
  have main := retainedTripleSetHolder_le_of_forall (S := A) (Y := YA) hA toA (V := avg[U])
    (β := β) (σ := σ) (c := (2 + C) * (H / P)) hM (by positivity)
    (fun i y hy ↦ hval i _ (hf i) y hy) fun i y y' γ hy _ hd hγ h₀ h₁ ↦ ?_
  · refine main.trans_eq ?_
    rw [← hPdef]
    field_simp
    ring
  · have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ by
      subst h
      rw [pow_zero, Nat.sub_self, Nat.mul_zero, Nat.le_zero, Blocks.dinf_eq_zero] at hd
      simp [hd, Transports.d1_self] at h₀
    have hreg := sh.isRegularAverage_siteNbhd hU hα hn hY hP hy
    have hsub (x : Site Fine) (hx : x ∈ PairTerms.finFine sh.fine YB) : sh.fine.ef x ∈ YB :=
      PairTerms.mem_finFine.1 hx
    have hfin : HolderBoundOn U (PairTerms.finFine sh.fine YB) (PairTerms.finFine sh.fine YB)
        ((2 * hS A + 1) * A.L ^ n) cell f (2 * (H / P)) β₀ := by
      rw [← L_eq A, ← pow_succ', hPdef, hunit]
      exact holderBoundOn_of_retainedTripleSetHolder (S := sh.fine) hB hU.gauge hsub cell
    have hmem {z : Site Coarse} (hz : Blocks.dinf z y ≤ A.L ^ n + 2) :
        z ∈ siteNbhd {y} (A.L ^ n + 2) := mem_siteNbhd.2 ⟨y, Finset.mem_singleton_self y, hz⟩
    have hr : 0 < (Blocks.d1 y y' : ℝ) / (A.L : ℝ) ^ n := div_pos (by exact_mod_cast h₀)
      (by positivity)
    have hr₁ : (Blocks.d1 y y' : ℝ) / (A.L : ℝ) ^ n ≤ 1 :=
      (div_le_one (by positivity)).2 (by exact_mod_cast h₁)
    refine (hhol _ _ _ _ hreg hfin (fun i x hx ↦ hf i x (hsub x hx)) i y y' γ
      (hmem (by simp)) (hmem ?_) hγ h₀ h₁ fun z hz ↦ ?_).trans ?_
    · rw [Blocks.dinf_comm]
      exact (Blocks.dinf_le_d1 y y').trans (h₁.trans (Nat.le_add_right _ _))
    · exact siteNbhd_mono subset_rfl (Nat.add_le_add_right h₁ 2)
        (ofs_mem_siteNbhd_of_mem_boxHull (hcell i) hz)
    · rw [Nat.cast_pow]
      have h₂ : C * (A.L : ℝ) ^ n * (α / ((A.L : ℝ) ^ (n + 1)) ^ 2) * (H / P) ≤ C * (H / P) := by
        rw [Nat.cast_pow] at hsω
        rw [mul_assoc C]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC hsω) hM
      exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_ge hr hr₁ hβ) (by positivity)
        (by positivity)

variable (G) in
/-- **The number `c` of `lem:regular-averages`**: the averages are defined and unitary, for the
plaquettes `α (a_{-1}/a_n)²`, `α ≤ c`. It depends on `G` only. -/
theorem exists_curvature_bound [NeZero N] (hG : IsClosed G.mats) :
    ∃ c > 0, c ≤ 1 ∧ ∃ r, G.IsLogRadius r ∧ ∀ α, 0 ≤ α → α ≤ c → ∀ L n : ℕ, 1 ≤ L →
      Real.sqrt N * (4 * (L : ℝ) ^ 2 * (α / ((L : ℝ) ^ (n + 1)) ^ 2)) ≤
        GaugeGroup.meanRadiusOf r := by
  obtain ⟨r, hr⟩ := GaugeGroup.exists_isLogRadius_of_isClosed hG
  have hr₀ := GaugeGroup.meanRadiusOf_pos hr.pos
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨min 1 (GaugeGroup.meanRadiusOf r / (4 * Real.sqrt N)), by positivity, min_le_left _ _,
    r, hr, fun α hα hαc L n hL ↦ ?_⟩
  have h₁ : α * (4 * Real.sqrt N) ≤ GaugeGroup.meanRadiusOf r :=
    (le_div_iff₀ (by positivity)).1 (hαc.trans (min_le_right _ _))
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h₂ : (L : ℝ) ^ 2 * (α / ((L : ℝ) ^ (n + 1)) ^ 2) ≤ α := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm α]
    gcongr
    exact le_self_pow₀ hL n.succ_ne_zero
  calc _ = 4 * Real.sqrt N * ((L : ℝ) ^ 2 *
        (α / ((L : ℝ) ^ (n + 1)) ^ 2)) := by ring
    _ ≤ 4 * Real.sqrt N * α := by gcongr
    _ ≤ _ := by linarith

/-- The size of the torus of run A: `4 L^n` is less than its number of sites per side. -/
theorem four_mul_pow_lt_coarse (hn : n ≤ A.k) : 4 * A.L ^ n < Coarse := by
  rw [nn_succ_succ (hS A) A.mT A.k 0, ← show SequenceAverages.N0 A = nn (hS A) A.mT A.k 0 from rfl,
    SequenceAverages.N0_eq]
  exact Scales.four_mul_pow_lt_size ⟨A.L, A.L_odd, A.three_le_L, A.k, A.mT, A.one_le_mT⟩ hn

end Average

/-! ### The two entries of the source map -/

/-- **The averages of the source forms in the Hölder norms of two runs** (Supplement
`eq:divergence-source-map`, `eq:two-form-average`, `lem:regular-averages`(i)), in the torus setting:
all sites of run A have the scale `n` and `Ω^B_1 = 𝕋`.  Let `Y_B` contain the points within `5a_n`
of `Y_A`, and let the plaquettes of the gauge field `U` in `Y_B` be at most `α (a_{-1}/a_n)²`,
`α ≤ c`.  With the transports of `Ũ = M(U)` on `Y_A` and those of `U` on `Y_B`,
`‖Q^{(2)}_1K‖_{β,Y_A} ≤ C ‖K‖_{β₀,Y_B}` and `‖Q'_1ψ‖_{β,Y_A} ≤ C ‖ψ‖_{β₀,Y_B}` for `β ≤ β₀ ≤ 1`.

The numbers `c` and `C` depend on `G` and `L` only.  The exponent `σ` of the weight `a_n^{-σ}` of
the norms is arbitrary; the norms of the sources have `σ = -2`. -/
theorem exists_holder_sourceMap_le {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (L : ℕ) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ {A : SeqDom} (sh : A.IsLocalShift), A.L = L → sh.E = Set.univ →
      ∀ n ≤ A.k, A.Ω n = Set.univ → A.Ω (n + 1) = ∅ →
      ∀ (U : Config N (SequenceAverages.N0 sh.fine)), LatticeKappa.IsGField G U →
      ∀ (YA YB : Set (Tor (ellT A.L A.mT))),
        (∀ x ∈ YA, ∀ z, dist z x ≤ 5 * sp A.L A.k n → z ∈ YB) →
      ∀ α, 0 ≤ α → α ≤ c → PlaqBoundHS U (sh.fine.ef ⁻¹' YB)
          (α * (a0 sh.fine / sp A.L A.k n) ^ 2) →
      ∀ β β₀ σ : ℝ, β ≤ β₀ → β₀ ≤ 1 →
      ∀ (K : Form2 N (SequenceAverages.N0 sh.fine)) (ψ : Form0 N (SequenceAverages.N0 sh.fine))
        (p : Form1 N (SequenceAverages.N0 sh.fine)),
        retainedTripleSetHolder (S := A) YA (sh.averageMap U) (fun _ ↦ 1) β σ
            (fun i : Fin 4 × Fin 4 ↦ (sh.sourceMap U (K, ψ, p)).1 i.1 i.2) ≤
          C * retainedTripleSetHolder (S := sh.fine) YB U (fun _ ↦ 1) β₀ σ
            (fun i : Fin 4 × Fin 4 ↦ K i.1 i.2) ∧
        retainedTripleSetHolder (S := A) YA (sh.averageMap U) (fun _ ↦ 1) β σ
            (fun _ : Unit ↦ (sh.sourceMap U (K, ψ, p)).2.1) ≤
          C * retainedTripleSetHolder (S := sh.fine) YB U (fun _ ↦ 1) β₀ σ (fun _ : Unit ↦ ψ) := by
  have := RetainedUnit.compactSpace_carrier G hG
  have hlie := GaugeGroup.lieInput_of_isClosed hG
  obtain ⟨c, hc, hc₁, r, hr, hsmall⟩ := exists_curvature_bound G hG
  refine ⟨c, hc, 3 + averageConst N ((L - 1) / 2),
    add_nonneg zero_le_three (averageConst_nonneg _ _), ?_⟩
  rintro A sh rfl hE n hn hΩ hΩ' U hU YA YB hY α hα hαc hP β β₀ σ hβ hβ₀ K ψ p
  rw [sh.curvature_eq] at hP
  have hω : Real.sqrt N * (4 * (2 * hS A + 1 : ℕ) ^ 2 * (α / ((A.L : ℝ) ^ (n + 1)) ^ 2)) ≤
      GaugeGroup.meanRadiusOf r := by
    rw [← L_eq A]
    exact hsmall α hα hαc A.L n A.Lpos
  have hs := four_mul_pow_lt_coarse hn
  have hA := sc_eq_of_single_layer hΩ hΩ'
  have hB := sh.sc_fine_eq hE hΩ hΩ'
  constructor
  · -- the average of the `2`-form
    have e : (fun i : Fin 4 × Fin 4 ↦ (sh.sourceMap U (K, ψ, p)).1 i.1 i.2) = fun i ↦
        Form0.castₗ (nn_succ_succ (hS A) A.mT A.k 0)
          (Q2step (hS A) A.mT (A.k + 1) 0 U K i.1 i.2) :=
      funext fun i ↦ funext fun x ↦
        Form2.cast_apply_eq (nn_succ_succ (hS A) A.mT A.k 0)
          (Q2step (hS A) A.mT (A.k + 1) 0 U K) i.1 i.2 x
    rw [e]
    refine sh.retainedTripleSetHolder_average_le hU hα (hαc.trans hc₁) hA hB hY hP hβ
      (cell := fun i ↦ plaqCell i.1 i.2) (fun _ _ hv κ ↦ mem_Icc_of_mem_plaqCell hv κ)
      (fun i M hM y hy ↦ ?_) fun X Y c' M hreg hf hM ↦ ?_
    · have hy₀ := (norm_nonneg _).trans (hM _ (sh.ef_ofs_up_mem hY hy (v := 0) fun _ ↦ by simp))
      refine norm_Q2step_le hU.gauge hy₀ fun x a ha b hb ↦ hM _ ?_
      rw [← RegularAverages.ofs_sq]
      refine sh.ef_ofs_up_mem hY hy fun κ ↦ ?_
      have := BlockPaths.offP_inM (hS sh.fine) x κ
      have hh : hS sh.fine = hS A := rfl
      simp only [Pi.add_apply, Pi.single_apply]
      split_ifs <;> omega
    · exact hreg.holderBoundOn_Q2step (Nat.succ_pos _) hlie hr (hω.trans hr.meanRadiusOf_le) hβ₀
        hs hf fun μ ν x hx ↦ hM (μ, ν) x
          (by simpa [LatticePaths.ofs_zero] using hx 0 (zero_mem_plaqCell μ ν))
  · -- the average of the `0`-form
    refine sh.retainedTripleSetHolder_average_le hU hα (hαc.trans hc₁) hA hB hY hP hβ
      (cell := fun _ ↦ siteCell) (fun _ v hv κ ↦ by simp [Set.mem_singleton_iff.1 hv])
      (g := fun _ ↦ QpStep (hS A) A.mT (A.k + 1) 0 U ψ) (fun i M hM y hy ↦ ?_)
      fun X Y c' M hreg hf hM ↦ ?_
    · have hblock (v : Fin 4 → ℤ) (hv : AxialReference.InM (hS A) v) :=
        sh.ef_ofs_up_mem hY hy (v := v) fun κ ↦ by have := hv κ; omega
      refine norm_QpStep_le hU (hP.mono ?_ le_rfl) (by positivity) hlie hr hω fun x ↦
        hM _ (hblock _ (BlockPaths.offP_inM (hS A) x))
      rintro _ ⟨v, hv, rfl⟩
      exact hblock v hv
    · exact hreg.holderBoundOn_QpStep (Nat.succ_pos _) hlie hr hω hβ₀ hs hf (hM ())

end CoreLean.Lattices.SeqDom.IsLocalShift
