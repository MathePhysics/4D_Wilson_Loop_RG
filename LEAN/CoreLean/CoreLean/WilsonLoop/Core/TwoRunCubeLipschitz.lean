module

public import CoreLean.PhiBox
public import CoreLean.WilsonLoop.Core.TwoRunFieldA
import CoreLean.WilsonLoop.Core.ArtefactIncrementBound
import CoreLean.WilsonLoop.Core.LocalisedArtefactStepCube
import CoreLean.WilsonLoop.Core.TwoRunShiftedArgument

/-!
# The cube action of run A at two nearby fields

The cube function `Φ^A_□` of run A is compared at two fields which differ by `Δ`, in the norm
`‖·‖_{1,β}`.  In the torus setting all sites of run A have the scale `n`, so each site of the
support of `ζ_□` costs at most `C ‖Δ‖ (a₀/a_n)⁴`, and there are at most `(2L^{m+n})⁴` of them.  The
curvature of `Ũ` is controlled in `Y` only; at a plaquette which is not near `Z(σ)` the difference
of the two fields vanishes.

## Main statements

* `DirectAction.norm_phiBox_sub_le_card_mul`: the Lipschitz bound of `Φ_ζ` in one unit `a`, where
  the difference may vanish at a plaquette in the place of a bound of the configuration.
* `StepCubes.card_cubeZeta_support_le`: the number of the sites of the support of `ζ_□`, for a
  cube of the side `L^m a_n`.
* `norm_phiBox_cubeZeta_sub_le`: on a sequence with one layer, the cube function is Lipschitz in
  the norm `‖·‖_{1,β}`, if the plaquettes near the support of the difference are small.
* `TwoRunStep.exists_averageMap_mem_carrier_and_plaq_sub_one_le`: the values and the plaquettes of
  the average of a gauge field of run B, from the plaquettes of the field in the blocks.
* `TwoRunStep.exists_quadA_mem_carrier_and_plaq_sub_one_le`: in `Y` the values of `Ũ` lie in `G`,
  and its plaquettes are within `C α (a₀/a_n)²` of `1`.
* `TwoRunStep.exists_plaq_quadA_sub_one_le`: in `Y` the values of `Ũ` are isometries, and its
  plaquettes are within `C α (a₀/a_n)²` of `1`.
* `TwoRunStep.exists_norm_phiBox_sub_le`: for a field `A₀` and a form `Δ` supported on the
  bonds of `Z(σ)`, of the size at most `c`, `|Φ^A_□(A₀ + Δ) - Φ^A_□(A₀)| ≤ C M⁴ ‖Δ‖_{1,β}`.

## References

* Supplement `prop:two-run-remainder`(ii), `def:two-run-step`.
* Core, the proof of `lem:remainder-local`; `prop:regular-averages`(i), `def:step-cubes`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

/-! ### The Lipschitz bound in one unit -/

namespace DirectAction

open MovedPlaquette

variable {N n : ℕ} [NeZero N] [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The action of a weight is Lipschitz, in one unit `a`** (Core, the proof of
`lem:remainder-local`): let `a‖A₀‖ ≤ ρ/2`, `a²‖D A₀‖ ≤ ρ`, `a‖Δ‖ ≤ d` and `a²‖D Δ‖ ≤ 2d` at all
bonds, and let `ζ` have values in `[0, 1]`.  If at each plaquette of the support of `ζ` either `Δ`
vanishes on its bonds, or the transports have `‖Ad‖ ≤ 2` and the plaquette is within `α (η/a)²` of
`1`, then `|Φ_ζ(A₀ + Δ) - Φ_ζ(A₀)|` is at most the number of sites of the support of `ζ` times
`252 d (√N α + 10ρ)(η/a)⁴`. -/
theorem norm_phiBox_sub_le_card_mul (U : Config N n) (A₀ Δ : Form1 N n) (ζ : Site n → ℝ)
    (hζ : ∀ x, 0 ≤ ζ x ∧ ζ x ≤ 1) {η a ρ α d : ℝ} (hη : 0 < η) (ha : η ≤ a) (hρ : 0 < ρ)
    (hρs : ρ ≤ 1 / 512) (hα : 0 ≤ α) (hαs : Real.sqrt N * α ≤ 1 / 512) (hd : 0 < d)
    (hdρ : 4 * d ≤ ρ) (hA₀ : ∀ μ x, a * ‖A₀ μ x‖ ≤ ρ / 2)
    (hDA₀ : ∀ μ ν x, a ^ 2 * ‖Dcov U A₀ η μ ν x‖ ≤ ρ) (hΔ : ∀ μ x, a * ‖Δ μ x‖ ≤ d)
    (hDΔ : ∀ μ ν x, a ^ 2 * ‖Dcov U Δ η μ ν x‖ ≤ 2 * d)
    (hU : ∀ x, ζ x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
      (Δ μ x = 0 ∧ Δ ν (x + unit n μ) = 0 ∧ Δ μ (x + unit n ν) = 0 ∧ Δ ν x = 0) ∨
        (∀ Z : Mat, ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖) ∧ (∀ Z : Mat, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖) ∧
        hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤ α * (η / a) ^ 2) :
    ‖phiBox ζ U η (A₀ + Δ) - phiBox ζ U η A₀‖ ≤
      #{x | ζ x ≠ 0} * (252 * d * (Real.sqrt N * α + 10 * ρ) * (η / a) ^ 4) := by
  refine (phiBox_lipschitz (NeZero.one_le) U A₀ Δ ζ (fun x ↦ (hζ x).1) hη hρ hρs (fun _ ↦ a)
    (fun _ ↦ α) (fun _ ↦ d) fun x hx ↦ ⟨ha, hα, hd, hdρ, hαs, fun μ ν hμν ↦
      (hU x hx μ ν hμν).imp_right fun h ↦ ⟨h.1, h.2.1, h.2.2,
        ⟨hA₀ _ _, hA₀ _ _, hA₀ _ _, hA₀ _ _, hDA₀ _ _ _, hDA₀ _ _ _⟩,
        ⟨hΔ _ _, hΔ _ _, hΔ _ _, hΔ _ _, hDΔ _ _ _, hDΔ _ _ _⟩⟩⟩).trans ?_
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun x _ ↦ ?_
  have ha₀ : 0 < a := hη.trans_le ha
  split_ifs with hx
  · refine (mul_le_of_le_one_left (by positivity) (hζ x).2).trans_eq ?_
    ring
  · rw [not_not.1 hx, zero_mul]

end DirectAction

/-! ### The support of the weight of a cube -/

namespace StepCubes

open Lattices SeqDom SequenceAverages WalkLocal WalkFamilies

/-- **The support of `ζ_□` has at most `(2L^{m+n})⁴` sites**, for a cube of the side `L^m a_n` (Core
`def:step-cubes`): in each direction they lie in an interval of `4/3` of the side.  Upstream's
`WalkFamilies.card_stepZeta_support` is the case `m = m_M`. -/
theorem card_cubeZeta_support_le (S : SeqDom) (m n : ℕ) {q : ℕ} (k : Fin 4 → Fin q) :
    #{x : Site (SequenceAverages.N0 S) |
      cubeZeta (ellT S.L S.mT) (piSide (S := S) m n) k (S.ef x) ≠ 0} ≤ (2 * S.L ^ (m + n)) ^ 4 := by
  classical
  set P := S.L ^ (m + n) with hP
  have hP₁ : (1 : ℝ) ≤ P := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
  have ha := a0_pos S
  have hs : piSide (S := S) m n = P * a0 S := by
    rw [piSide_eq_sp, hP, sp]
    push_cast
    rfl
  let I (μ : Fin 4) : Finset ℤ := Icc ⌈(P : ℝ) * ((k μ : ℕ) + 1 / 2) - 2 / 3 * P⌉
    ⌊(P : ℝ) * ((k μ : ℕ) + 1 / 2) + 2 / 3 * P⌋
  have hI (μ : Fin 4) : #(I μ) ≤ 2 * P := by
    have h₁ := Int.floor_le ((P : ℝ) * ((k μ : ℕ) + 1 / 2) + 2 / 3 * P)
    have h₂ := Int.le_ceil ((P : ℝ) * ((k μ : ℕ) + 1 / 2) - 2 / 3 * P)
    rw [Int.card_Icc, Int.toNat_le, ← Int.lt_add_one_iff]
    have h : ((⌊(P : ℝ) * ((k μ : ℕ) + 1 / 2) + 2 / 3 * P⌋ + 1 -
        ⌈(P : ℝ) * ((k μ : ℕ) + 1 / 2) - 2 / 3 * P⌉ : ℤ) : ℝ) <
          (((2 * P : ℕ) : ℤ) + 1 : ℤ) := by
      push_cast
      linarith
    exact_mod_cast h
  have hsub : ({x : Site (SequenceAverages.N0 S) |
      cubeZeta (ellT S.L S.mT) (piSide (S := S) m n) k (S.ef x) ≠ 0} : Finset _) ⊆
      Fintype.piFinset fun μ ↦ (I μ).image fun j : ℤ ↦ (j : ZMod (SequenceAverages.N0 S)) := by
    intro x hx
    refine Fintype.mem_piFinset.2 fun μ ↦ ?_
    obtain ⟨j, hj, hle⟩ := WilsonLoop.exists_int_abs_sub_le_of_cubeZeta_ne_zero (a := a0 S)
      (ellT_eq_N S.Lpos (SequenceAverages.N0_eq S)) (hs ▸ by positivity) k x
      (mem_filter.1 hx).2 μ
    refine mem_image.2 ⟨j, mem_Icc.2 ?_, hj⟩
    have h : |(j : ℝ) - P * ((k μ : ℕ) + 1 / 2)| ≤ 2 / 3 * P := by
      refine le_of_mul_le_mul_left ?_ ha
      rw [← abs_of_pos ha, ← abs_mul, abs_of_pos ha]
      rw [hs] at hle
      refine (congrArg _ ?_).trans_le (hle.trans_eq ?_) <;> ring
    obtain ⟨h₁, h₂⟩ := abs_le.1 h
    exact ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  refine (card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  refine (prod_le_prod fun μ _ ↦ card_image_le.trans (hI μ)).trans_eq ?_
  simp

end StepCubes

open Lattices SequenceAverages MultiscaleAverages in
/-- In Supplement `def:two-run-step`, a box of radius `jL` fine steps about a site of run A
has radius at most `j a₀` in the torus. This holds for any local shift. -/
theorem Lattices.SeqDom.IsLocalShift.dist_fine_ef_le_of_dinf_up_le
    {A : SeqDom} (sh : A.IsLocalShift) {j : ℕ} {y : Site (nn (hS A) A.mT (A.k + 1) 1)}
    {z : Site (SequenceAverages.N0 sh.fine)}
    (hz : Blocks.dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ j * (2 * hS A + 1)) :
    dist (sh.fine.ef z) (A.ef (y.cast (nn_succ_succ (hS A) A.mT A.k 0))) ≤ j * a0 A := by
  rw [sh.dist_fine_ef_ef_cast, sh.a0_eq_mul_a0_fine, ← mul_assoc]
  rw [← L_eq A] at hz
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (a0_pos sh.fine).le

namespace WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies LatticePaths BlockHolonomies BlockPaths RegularAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `a₀ ≤ a_n`. -/
theorem a0_le_spacing (T : TwoRunStep hG ν) : a0 T.A ≤ T.spacing :=
  T.A.sp_zero ▸ T.A.sp_mono (Nat.zero_le T.n)

/-! ### The averaged configuration in `Y` -/

variable (hG ν) in
/-- **The average of a gauge field at a plaquette** (Core `prop:regular-averages`(i)), on the
lattices of a step: if the plaquettes of a gauge field `V` of run B in the box of the plaquette
`p_{μμ'}(y)` and in the boxes of its four bonds are within `D L⁻²` of `1`, `D ≤ c`, then `M(V)` has
values in `G` on the bond `(y, μ)` and `|M(V)(∂p) - 1| ≤ 2D`. -/
theorem exists_averageMap_mem_carrier_and_plaq_sub_one_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν) (V : Config N (SequenceAverages.N0 T.shift.fine)),
      LatticeKappa.IsGField G V → ∀ {D : ℝ}, 0 ≤ D → D ≤ c →
      ∀ (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)) {μ μ' : Fin 4}, μ ≠ μ' →
      PlaqBoundHS V (boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A))
        (hiD (hS T.A) μ μ')) (D / (T.A.L : ℝ) ^ 2) →
      (∀ κ z, RetainedUnit.PlaqBond μ μ' y κ z →
        PlaqBoundHS V (boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 z) (loD (hS T.A))
          (hiD (hS T.A) κ κ)) (D / (T.A.L : ℝ) ^ 2)) →
      T.shift.averageMap V μ (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)) ∈ G.carrier ∧
        hs (((plaq (T.shift.averageMap V) μ μ' (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)) :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤ 2 * D := by
  have := RetainedUnit.compactSpace_carrier G hGc
  obtain ⟨c, _, hc, -, H⟩ := exists_avgM_plaquette_bounds (h := (ν.L - 1) / 2) hG
  refine ⟨c, hc, fun T V hV D hD hDc y μ μ' hμ hP hb ↦ ?_⟩
  rw [← show hS T.A = (ν.L - 1) / 2 by rw [hS, T.L_eq]] at H
  have hL : T.A.L = 2 * hS T.A + 1 := L_eq T.A
  have h12 := T.twelve_le_L
  have hn : 4 * hS T.A + 4 ≤ nn (hS T.A) T.A.mT (T.A.k + 1) 0 :=
    four_mul_add_four_le_nn (by omega) (by have := T.A.one_le_mT; omega) (Nat.succ_pos _)
  rw [hL] at hP hb
  obtain ⟨hmem, hplaq, -⟩ := H (nn_succ (hS T.A) T.A.mT (T.A.k + 1) 0 (Nat.succ_pos _)) (by omega)
    V hV (Mcfg (hS T.A) T.A.mT (T.A.k + 1) (fun _ ↦ True)
      (fun W ↦ LogM (W : Mat)) 0 V) (up (hS T.A) T.A.mT (T.A.k + 1) 0) (fun _ _ ↦ rfl)
    (fun κ z ↦ Mcfg_LogM _ _ _ _ _ _ _) 1 y μ μ' hD hDc hP hb
  rw [show T.shift.averageMap V = (Mcfg (hS T.A) T.A.mT (T.A.k + 1) (fun _ ↦ True)
      (fun W ↦ LogM (W : Mat)) 0 V).cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) from rfl,
    Config.cast_apply_cast, plaq_cast]
  exact ⟨hmem μ y (RetainedUnit.plaqBond_1 μ μ' y), hplaq⟩

variable (hG ν) in
/-- **The averaged configuration in `Y`** (Supplement `def:two-run-step`(ii); Core
`prop:regular-averages`(i)): if the sites of run B within `4a₀` of `x` lie in `Y`, the values of
`Ũ = M(U^B)` at the bonds which begin at `x` lie in `G`, and the plaquettes of `Ũ` at `x` are within
`C α (a₀/a_n)²` of `1`. -/
theorem exists_quadA_mem_carrier_and_plaq_sub_one_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c → ∀ x,
      (∀ z, dist (T.shift.fine.ef z) (T.A.ef x) ≤ 4 * a0 T.A → T.shift.fine.ef z ∈ T.Y) →
      (∀ μ, T.quadA.U μ x ∈ G.carrier) ∧ ∀ μ μ',
        hs (((plaq T.quadA.U μ μ' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
          C * T.α * (a0 T.A / T.spacing) ^ 2 := by
  obtain ⟨c, hc, H⟩ := exists_averageMap_mem_carrier_and_plaq_sub_one_le hG ν hGc
  refine ⟨c, hc, 2, zero_le_two, fun T hT x hx ↦ ?_⟩
  suffices key : ∀ μ μ', μ ≠ μ' → T.quadA.U μ x ∈ G.carrier ∧
      hs (((plaq T.quadA.U μ μ' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
        2 * T.α * (a0 T.A / T.spacing) ^ 2 by
    refine ⟨fun μ ↦ ?_, fun μ μ' ↦ ?_⟩
    · obtain ⟨μ', hμ⟩ := exists_ne μ
      exact (key μ μ' hμ.symm).1
    · rcases eq_or_ne μ μ' with rfl | hμ
      · rw [plaq_self, Units.val_one, sub_self, SupportCont.hs_zero]
        have := T.α_nonneg
        positivity
      · exact (key μ μ' hμ).2
  intro μ μ' hμ
  obtain ⟨y, rfl⟩ : ∃ y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1),
      y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) = x :=
    (Site.castEquiv (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)).surjective x
  set D := T.α * (a0 T.A / T.spacing) ^ 2 with hD
  have hDc : D ≤ c := by
    have h : a0 T.A / T.spacing ≤ 1 := (div_le_one T.spacing_pos).2 T.a0_le_spacing
    have := mul_le_of_le_one_right T.α_nonneg
      (pow_le_one₀ (n := 2) (div_pos (a0_pos T.A) T.spacing_pos).le h)
    linarith
  -- the plaquettes of `U^B` in the sets within `2L` steps of the centre of the block
  have hP {R : Set (Site (nn (hS T.A) T.A.mT (T.A.k + 1) 0))} (hR : ∀ z ∈ R, Blocks.dinf z
      (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ 2 * (2 * hS T.A + 1)) :
      PlaqBoundHS T.quadB.U R (D / (T.A.L : ℝ) ^ 2) := by
    refine T.curvature.mono (fun z hz ↦ hx z ?_) (le_of_eq ?_)
    · exact (T.shift.dist_fine_ef_le_of_dinf_up_le (hR z hz)).trans
        (by norm_num; linarith only [a0_pos T.A])
    · have hL₀ : (T.A.L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 T.A.Lpos.ne'
      rw [hD, T.shift.a0_eq_mul_a0_fine, spacing]
      field_simp
  rw [mul_assoc]
  exact H T T.quadB.U T.gauge (mul_nonneg T.α_nonneg (sq_nonneg _)) hDc y hμ
    (hP fun z hz ↦ dinf_le_of_mem_boxR_of_bounds hz fun κ ↦ by
      simp only [loD, hiD]; split <;> omega)
    fun κ z hz ↦ hP fun w hw ↦ dinf_le_of_plaqBond_boxR (Nat.succ_pos _) hμ hz hw

variable (hG ν) in
/-- **The averaged configuration in `Y`** (Supplement `def:two-run-step`(ii); Core
`prop:regular-averages`(i)): if the sites of run B within `4a₀` of `x` lie in `Y`, the value of
`Ũ = M(U^B)` at a bond which begins at `x` lies in `G`, so that its adjoint action is an isometry,
and the plaquettes of `Ũ` at `x` are within `C α (a₀/a_n)²` of `1`. -/
theorem exists_plaq_quadA_sub_one_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c → ∀ μ μ' x, μ ≠ μ' →
      (∀ z, dist (T.shift.fine.ef z) (T.A.ef x) ≤ 4 * a0 T.A → T.shift.fine.ef z ∈ T.Y) →
      (∀ Z : Mat, ‖Ad (T.quadA.U μ x) Z‖ ≤ ‖Z‖) ∧
      hs (((plaq T.quadA.U μ μ' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
        C * T.α * (a0 T.A / T.spacing) ^ 2 := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_quadA_mem_carrier_and_plaq_sub_one_le hG ν hGc
  refine ⟨c, hc, C, hC, fun T hT μ μ' x _ hx ↦ ?_⟩
  obtain ⟨hmem, hplaq⟩ := H T (by linarith [T.γ_nonneg]) x hx
  exact ⟨fun Z ↦ (G.opNorm_Ad (hmem μ) Z).le, hplaq μ μ'⟩

/-! ### The cube function near a field -/

/-- **The norm `‖·‖_{1,β}` on a sequence with one layer**: it bounds the field in the unit `a_n` and
its covariant differences in the unit `a_n²` at every site, because all sites have the scale `n`. -/
theorem _root_.CoreLean.WilsonLoop.sp_mul_norm_le_responseNorm {S : SeqDom} {n : ℕ}
    (hΩ : S.Ω n = Set.univ) (hΩ' : S.Ω (n + 1) = ∅) (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    sp S.L S.k n * ‖A μ x‖ ≤ retainedTripleResponseNorm U (fun _ ↦ 1) β A ∧
      ∀ μ', sp S.L S.k n ^ 2 * ‖MovedPlaquette.Dcov U A (a0 S) μ' μ x‖ ≤
        retainedTripleResponseNorm U (fun _ ↦ 1) β A := by
  have hs : vectorBlockSpacing S x = sp S.L S.k n := by
    rw [vectorBlockSpacing_eq_sp, sc_eq_of_single_layer hΩ hΩ']
  have h := retainedTripleResponseNorm_field_le U (fun _ ↦ 1) (fun _ ↦ one_pos) β A
  rw [← hs]
  exact ⟨(vectorBlockSpacing_mul_norm_le_landauFieldNorm _ _ _ _).trans h,
    fun μ' ↦ (vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm _ _ μ' μ x).trans h⟩

/-- **The cube function is Lipschitz on a sequence with one layer** (Core, the proof of
`lem:remainder-local`): let all sites have the scale `n`, `‖A₀‖_{1,β} ≤ 1/1024` and
`‖Δ‖_{1,β} ≤ 1/2048`.  If the transports and the plaquettes at the sites within `a₀` of the support
of `Δ` are bounded, the latter by `α (a₀/a_n)²`, then
`|Φ_□(A₀ + Δ) - Φ_□(A₀)| ≤ 4032 M⁴ ‖Δ‖_{1,β}`, `M = L^m`. -/
theorem _root_.CoreLean.WilsonLoop.norm_phiBox_cubeZeta_sub_le {S : SeqDom} {m n q : ℕ}
    (hΩ : S.Ω n = Set.univ) (hΩ' : S.Ω (n + 1) = ∅) (k : Fin 4 → Fin q)
    {U : Config N (SequenceAverages.N0 S)} {A₀ Δ : Form1 N (SequenceAverages.N0 S)} {α β : ℝ}
    (hα : 0 ≤ α) (hαs : Real.sqrt N * α ≤ 1 / 512)
    (hA₀ : retainedTripleResponseNorm U (fun _ ↦ 1) β A₀ ≤ 1 / 1024)
    (hΔ : retainedTripleResponseNorm U (fun _ ↦ 1) β Δ ≤ 1 / 2048)
    (hU : ∀ x, (∃ κ z, Δ κ z ≠ 0 ∧ dist (S.ef z) (S.ef x) ≤ a0 S) → ∀ μ ν : Fin 4, μ < ν →
      (∀ Z : Mat, ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖) ∧ (∀ Z : Mat, ‖Ad (U ν x) Z‖ ≤ 2 * ‖Z‖) ∧
      hs (((plaq U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
        α * (a0 S / sp S.L S.k n) ^ 2) :
    ‖DirectAction.phiBox (fun x ↦ StepCubes.cubeZeta (ellT S.L S.mT) (piSide (S := S) m n) k
          (S.ef x)) U (a0 S) (A₀ + Δ) -
        DirectAction.phiBox (fun x ↦ StepCubes.cubeZeta (ellT S.L S.mT) (piSide (S := S) m n) k
          (S.ef x)) U (a0 S) A₀‖ ≤
      4032 * ((S.L : ℝ) ^ m) ^ 4 * retainedTripleResponseNorm U (fun _ ↦ 1) β Δ := by
  have ha := a0_pos S
  have hbd (μ x) := sp_mul_norm_le_responseNorm hΩ hΩ' U β Δ μ x
  have hbA (μ x) := sp_mul_norm_le_responseNorm hΩ hΩ' U β A₀ μ x
  have hsp : 0 < sp S.L S.k n := Lattices.sp_pos S.Lpos _
  have hd₀ : 0 ≤ retainedTripleResponseNorm U (fun _ ↦ 1) β Δ :=
    (mul_nonneg hsp.le (norm_nonneg _)).trans (hbd 0 0).1
  obtain hd₀ | hd₀ := hd₀.eq_or_lt
  · have : Δ = 0 := funext fun μ ↦ funext fun x ↦ norm_le_zero_iff.1
      (nonpos_of_mul_nonpos_right ((hbd μ x).1.trans_eq hd₀.symm) hsp)
    rw [← hd₀, this, add_zero, sub_self, norm_zero, mul_zero]
  have key := DirectAction.norm_phiBox_sub_le_card_mul U A₀ Δ
    (fun x ↦ StepCubes.cubeZeta (ellT S.L S.mT) (piSide (S := S) m n) k (S.ef x))
    (fun x ↦ ⟨StepCubes.cubeZeta_nonneg _ _ _ _, StepCubes.cubeZeta_le_one _ _ _ _⟩) ha
    (S.sp_zero ▸ S.sp_mono (Nat.zero_le n)) (ρ := 1 / 512) (by norm_num) le_rfl hα hαs hd₀
    (by linarith) (fun μ x ↦ (hbA μ x).1.trans (by linarith))
    (fun μ μ' x ↦ ((hbA μ' x).2 μ).trans (by linarith)) (fun μ x ↦ (hbd μ x).1)
    (fun μ μ' x ↦ ((hbd μ' x).2 μ).trans (by linarith)) fun x _ μ ν hμν ↦ ?_
  · refine key.trans ?_
    have hLn : a0 S / sp S.L S.k n = ((S.L : ℝ) ^ n)⁻¹ := by
      rw [show sp S.L S.k n = (S.L : ℝ) ^ n * a0 S from rfl, div_mul_cancel_right₀ ha.ne']
    have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    have hcard := StepCubes.card_cubeZeta_support_le S m n k
    calc _ ≤ ((2 * S.L ^ (m + n)) ^ 4 : ℕ) *
          (252 * retainedTripleResponseNorm U (fun _ ↦ 1) β Δ * 1 *
            (a0 S / sp S.L S.k n) ^ 4) := by
          gcongr
          linarith
      _ = _ := by
          rw [hLn]
          push_cast
          field_simp
          ring
  -- at a plaquette which is not near the support of `Δ` the form vanishes
  by_cases hx : ∃ κ z, Δ κ z ≠ 0 ∧ dist (S.ef z) (S.ef x) ≤ a0 S
  · exact Or.inr (hU x hx μ ν hμν)
  · have hz {z} (hz : dist (S.ef z) (S.ef x) ≤ a0 S) (κ) : Δ κ z = 0 := by
      by_contra h
      exact hx ⟨κ, z, h, hz⟩
    have h₀ : dist (S.ef x) (S.ef x) ≤ a0 S := (dist_self _).trans_le ha.le
    exact Or.inl ⟨hz h₀ _, hz (dist_ef_add_unit x μ) _, hz (dist_ef_add_unit x ν) _, hz h₀ _⟩

/-- **The margin of `Y` around `Z(σ)`** (Core `def:parameter-operators`(i)): the sites of run B
within `4a₀` of a neighbour of a site of `Z(σ)` lie in `Y`. -/
theorem IsParameter.fine_mem_of_dist_zA {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
    {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
    (hs : T.IsParameter Yc σ s) {x w : Site (SequenceAverages.N0 T.A)}
    (hw : T.A.ef w ∈ T.zA Yc σ) (hwx : dist (T.A.ef w) (T.A.ef x) ≤ a0 T.A)
    {z : Site (SequenceAverages.N0 T.shift.fine)}
    (hz : dist (T.shift.fine.ef z) (T.A.ef x) ≤ 4 * a0 T.A) : T.shift.fine.ef z ∈ T.Y := by
  have ha := a0_pos T.A
  have han := T.a0_le_spacing
  refine hs.region_subset (hs.fine_mem_region_of_dist
    (mem_enlargement_of_dist ⟨_, hw, by rw [dist_self]; positivity⟩) ?_)
  linarith [dist_triangle_right (T.shift.fine.ef z) (T.A.ef w) (T.A.ef x)]

variable (hG ν) in
/-- **The cube function `Φ^A_□` is Lipschitz in the norm `‖·‖_{1,β}`** (Supplement
`prop:two-run-remainder`(ii); Core, the proof of `lem:remainder-local`): for `α + γ ≤ c`, a field
`A₀` with `‖A₀‖_{1,β} ≤ c` and a form `Δ` which vanishes off the bonds of `Z(σ)`, with
`‖Δ‖_{1,β} ≤ c`, `|Φ^A_□(A₀ + Δ) - Φ^A_□(A₀)| ≤ C M⁴ ‖Δ‖_{1,β}`. -/
theorem exists_norm_phiBox_sub_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ A₀ Δ : Form1 N (SequenceAverages.N0 T.A),
        (∀ μ, ∀ x ∉ SequenceOperators.bondsOf (T.A.ef ⁻¹' T.zA Yc σ) μ, Δ μ x = 0) →
        T.normA A₀ ≤ c → T.normA Δ ≤ c → ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖DirectAction.phiBox
            (fun x ↦ StepCubes.cubeZeta (ellT T.A.L T.A.mT) (piSide (S := T.A) T.m T.n) k
              (T.A.ef x)) T.quadA.U (a0 T.A) (A₀ + Δ) -
          DirectAction.phiBox
            (fun x ↦ StepCubes.cubeZeta (ellT T.A.L T.A.mT) (piSide (S := T.A) T.m T.n) k
              (T.A.ef x)) T.quadA.U (a0 T.A) A₀‖ ≤
          C * ((T.A.L : ℝ) ^ T.m) ^ 4 * T.normA Δ := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H⟩ := exists_plaq_quadA_sub_one_le hG ν hGc
  refine ⟨min c₁ (min (1 / 2048) (1 / (512 * (Real.sqrt N * C₁ + 1)))), by positivity,
    4032, by norm_num, ?_⟩
  intro T hT Yc σ s hs A₀ Δ hΔ hA₀ hd q k
  obtain ⟨hT₁, -, hT₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨-, hA₀', -⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hA₀
  obtain ⟨-, hd', -⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hd
  have hα := T.α_nonneg
  have hsmall : Real.sqrt N * (C₁ * T.α) ≤ 1 / 512 := by
    have h : T.α ≤ 1 / (512 * (Real.sqrt N * C₁ + 1)) := by linarith [T.γ_nonneg]
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  refine norm_phiBox_cubeZeta_sub_le (T.Ω_eq _ le_rfl) T.Ω_succ_eq k (mul_nonneg hC₁ hα) hsmall
    (hA₀'.trans (by norm_num)) hd' ?_
  rintro x ⟨κ, w, hw, hwx⟩ μ μ' hμ
  have hwZ : T.A.ef w ∈ T.zA Yc σ := by
    by_contra h
    exact hw (hΔ κ w fun h' ↦ h h'.1)
  have hY (z) (hz : dist (T.shift.fine.ef z) (T.A.ef x) ≤ 4 * a0 T.A) :=
    hs.fine_mem_of_dist_zA hwZ hwx hz
  obtain ⟨h₁, h₂⟩ := H T hT₁ μ μ' x hμ.ne hY
  exact ⟨fun Z ↦ (h₁ Z).trans (by linarith [norm_nonneg Z]),
    fun Z ↦ ((H T hT₁ μ' μ x hμ.ne' hY).1 Z).trans (by linarith [norm_nonneg Z]), h₂⟩

/-- The field `𝓗^A` vanishes off the bonds of `Z(σ)` (Supplement
`prop:two-run-parameter-fields`). -/
theorem fieldA_apply_eq_zero (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)
    (𝔟 : LBond T.shift.fine → Mat) {μ : Fin 4} {x : Site (SequenceAverages.N0 T.A)}
    (hx : x ∉ SequenceOperators.bondsOf (T.A.ef ⁻¹' T.zA Yc σ) μ) : T.fieldA Yc σ s 𝔟 μ x = 0 :=
  ((mem_retainedTripleFineSpace_iff _).1
    (T.famA.solution Yc σ s T.quadA (T.shift.rowMap T.E_eq 𝔟)).2).2 μ x hx

end WilsonLoop.TwoRunStep

end CoreLean
