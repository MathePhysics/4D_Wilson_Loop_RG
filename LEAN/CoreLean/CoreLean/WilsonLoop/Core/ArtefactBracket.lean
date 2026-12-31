module

public import CoreLean.WilsonLoop.Core.ArtefactMinimiser
public import CoreLean.WilsonLoop.Core.LocalisedArtefact
public import CoreLean.WilsonLoop.Core.PlaquetteSites
import CoreLean.SF5a
import CoreLean.SS4b
import CoreLean.SFGaugeTransfer

/-!
# The blocking artefact of a plaquette

## Main results

* `actionTerm_sub_half_hs2_imW` and `exists_norm_actionTerm_sub_half_hs2_proj_le`
  compare a plaquette action with its quadratic curvature term.
* `exists_norm_blockBracket_le` estimates the difference between a coarse action term
  and the sum of the parallel fine terms assigned to it.
* `exists_norm_localised_artefact_le` sums with a localised weight.
* `exists_norm_action_average_sub_le_of_isMinimal` sums over the layers of run A.

## Implementation notes

Hilbert–Schmidt norms use the normalised trace. Orthogonality lets us square the
quadratic logarithm remainder. The same transported reference matrix controls the
curvature mean and the curvatures of the assigned plaquettes.

## References

Supplement, `prop:two-minima` (the blocking artefact), `lem:localised-artefact`,
`lem:artefact-minimiser` and `lem:average-curvature`.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo BlockHolonomies BlockPaths Blocks LatticeKappa LatticePaths RegularAverages

variable {N n : ℕ} {G : GaugeGroup N} {r : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [NeZero N]

/-- Orthogonal splitting into real and imaginary parts, after translation by a
skew-Hermitian matrix (Supplement, proof of `prop:two-minima`). -/
private theorem hs2_sub_one_sub_I_smul {W : GLN} (hW : (W : Mat) ∈ unitaryGroup (Fin N) ℂ)
    {A : Mat} (hA : Aᴴ = A) :
    hs2 ((W : Mat) - 1 - Complex.I • A) = hs2 (reW W - 1) + hs2 (imW W - A) := by
  set D := (W : Mat) - 1 - Complex.I • A
  have hR : D + Dᴴ = (2 : ℂ) • (reW W - 1) := by
    unfold D
    rw [reW, inv_coe_unitary hW, conjTranspose_sub, conjTranspose_sub,
      conjTranspose_one, conjTranspose_smul, hA, Complex.star_def, Complex.conj_I]
    module
  have hI : D - Dᴴ = (2 * Complex.I : ℂ) • (imW W - A) := by
    unfold D
    rw [imW, inv_coe_unitary hW, conjTranspose_sub, conjTranspose_sub,
      conjTranspose_one, conjTranspose_smul, hA, Complex.star_def, Complex.conj_I,
      smul_sub, smul_smul, mul_one_div_cancel (by simp), one_smul]
    module
  have hp := parallelogram_law_with_norm ℂ (flat D) (flat Dᴴ)
  rw [← map_add, ← map_sub, hR, hI] at hp
  simp only [norm_flat, hs_smul, hs_conjTranspose, norm_mul, Complex.norm_I,
    Complex.norm_ofNat, mul_one, mul_pow, hs_sq] at hp
  have hn : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  apply mul_left_cancel₀ (pow_ne_zero 2 hn.ne')
  linarith only [hp]

/-- Pythagoras bounds the loss under projection by the error of any approximation
in the complexified algebra (Supplement, proof of `prop:two-minima`). -/
theorem hs2_sub_hs2_proj_le (hG : G.LieInput) (X : Mat) {Y : Mat} (hY : Y ∈ G.lieC) :
    hs2 X - hs2 (piProj hG X) ≤ hs2 (X - Y) := by
  have e := (lieCE hG).norm_sq_eq_add_norm_sq_starProjection (flat X)
  rw [Submodule.starProjection_orthogonal_val] at e
  have h : ‖flat X - (lieCE hG).starProjection (flat X)‖ ≤ ‖flat X - flat Y‖ := by
    rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem ((mem_lieCE hG).2 hY)
  have H := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [eq_sub_of_add_eq' e.symm, ← flat_proj, ← map_sub] at H
  simp only [norm_flat, mul_pow, hs_sq, ← mul_sub] at H
  exact le_of_mul_le_mul_left H (by have := NeZero.pos N; positivity)

/-- Exact remainder before projecting the imaginary part, for the blocking artefact
of Supplement `prop:two-minima`. -/
theorem actionTerm_sub_half_hs2_imW [NeZero n] {U : Config N n} {μ ν : Fin 4} {x : Site n}
    (hp : (plaq U μ ν x : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    actionTerm U μ ν x - ((hs2 (imW (plaq U μ ν x)) / 2 : ℝ) : ℂ) =
      ((hs2 (reW (plaq U μ ν x) - 1) / 2 : ℝ) : ℂ) := by
  have e := hs2_sub_one_sub_I_smul hp (A := 0) conjTranspose_zero
  rw [smul_zero, sub_zero, sub_zero] at e
  rw [actionTerm_eq_half_mul_hs_sq hp, hs_sq, e, ← Complex.ofReal_sub]
  congr 1
  ring

/-- The quartic error for one plaquette in Supplement `prop:two-minima`.
The residual in the orthogonal splitting is bounded by the squared error of
approximating `W - 1` by `log W`. -/
theorem exists_norm_actionTerm_sub_half_hs2_proj_le (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} [NeZero n] {U : Config N n} {μ ν : Fin 4} {x : Site n},
      plaq U μ ν x ∈ G.carrier → ‖(plaq U μ ν x : Mat) - 1‖ ≤ c →
      ‖actionTerm U μ ν x - ((hs2 (piProj hG (imW (plaq U μ ν x))) / 2 : ℝ) : ℂ)‖ ≤
        2 * ‖(plaq U μ ν x : Mat) - 1‖ ^ 4 := by
  refine ⟨min r (1 / 2), lt_min hr.pos (by norm_num), ?_⟩
  intro n _ U μ ν x hW h
  obtain ⟨hrW, hsmall⟩ := le_min_iff.mp h
  have hu := G.unitary _ hW
  rw [eq_add_of_sub_eq (actionTerm_sub_half_hs2_imW hu), ← Complex.ofReal_add,
    ← Complex.ofReal_sub, Complex.norm_real]
  set W := plaq U μ ν x
  have hA := hr.smul_logM_mem_lie hW hrW
  have he := hs2_sub_one_sub_I_smul hu hA.1
  rw [smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul] at he
  have hproj := hs2_sub_hs2_proj_le hG (imW W) (GaugeGroup.lie_subset_lieC hA)
  have hlog := norm_LogM_sub_le hsmall
  rw [norm_sub_rev] at hlog
  have hsq := pow_le_pow_left₀ (hs_nonneg _) ((hs_le_opNorm (NeZero.pos N) _).trans hlog) 2
  rw [hs_sq, he] at hsq
  have hle := pow_le_pow_left₀ (hs_nonneg _) (hs_proj_le hG (imW W)) 2
  rw [hs_sq, hs_sq] at hle
  rw [Real.norm_of_nonneg (by linarith only [hle, hs2_nonneg (reW W - 1)])]
  linarith only [hsq, hproj]

/-! ### From one plaquette to a block -/

/-- One plaquette at spacing `b`, rescaled by `q = a²/b²` for comparison at spacing
`a` (Supplement, proof of `prop:two-minima`). -/
private theorem exists_scaled_actionTerm_bound (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {m : ℕ} [NeZero m] (X : GField G m) (μ ν : Fin 4)
      (x : Site m) {a q D : ℝ} {b : ℂ}, 0 < a → 1 ≤ q → q * ‖b‖ ^ 2 = a ^ 2 → D ≤ c →
      q * hs ((plaq X.toConfig μ ν x : Mat) - 1) ≤ 2 * D →
      a ^ 2 * hs (curv b hG X.toConfig μ ν x) ≤ 2 * D ∧
      ‖(q : ℂ) ^ 2 * actionTerm X.toConfig μ ν x -
        (((a ^ 2 * hs (curv b hG X.toConfig μ ν x)) ^ 2 / 2 : ℝ) : ℂ)‖ ≤ K * D ^ 4 := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  obtain ⟨c, hc, H⟩ := exists_norm_actionTerm_sub_half_hs2_proj_le hr hG
  refine ⟨c / (2 * Real.sqrt N), 2 * (2 * Real.sqrt N) ^ 4, by positivity, by positivity, ?_⟩
  intro m _ X μ ν x a q D b ha hq hb hD hX
  have hu := plaq_mem_unitary X.isGField_toConfig.gauge μ ν x
  set W := plaq X.toConfig μ ν x
  have hq₀ : 0 < q := by linarith
  have hb₀ : ‖b‖ ^ 2 ≠ 0 := right_ne_zero_of_mul (hb.symm ▸ pow_ne_zero 2 ha.ne')
  have e : a ^ 2 * hs (curv b hG X.toConfig μ ν x) = q * hs (piProj hG (imW W)) := by
    rw [curv, hs_smul, norm_inv, norm_pow, ← hb, ← mul_assoc, mul_inv_cancel_right₀ hb₀]
  rw [e]
  refine ⟨(mul_le_mul_of_nonneg_left ((hs_proj_le hG _).trans (hs_imW_le hu))
    hq₀.le).trans hX, ?_⟩
  have hw : q * ‖(W : Mat) - 1‖ ≤ 2 * Real.sqrt N * D := by
    refine (mul_le_mul_of_nonneg_left (opNorm_le_sqrt_mul_hs _) hq₀.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hX hN.le]
  have hsmall := (le_mul_of_one_le_left (norm_nonneg _) hq).trans
    (hw.trans ((le_div_iff₀' (by positivity)).1 hD))
  have h := H (U := X.toConfig) (μ := μ) (ν := ν) (x := x)
    (X.isGField_toConfig.hol_mem _) hsmall
  rw [mul_pow, hs_sq, mul_div_assoc, Complex.ofReal_mul, Complex.ofReal_pow, ← mul_sub,
    norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq₀.le]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg q)).trans ?_
  calc
    _ ≤ 2 * (q * ‖(W : Mat) - 1‖) ^ 4 := by
      rw [mul_pow, ← mul_assoc, ← mul_assoc, mul_comm (q ^ 2)]
      gcongr
      norm_num
    _ ≤ 2 * (2 * Real.sqrt N * D) ^ 4 := by gcongr
    _ = _ := by ring

/-- Difference of two quadratic terms in the same units, with remainders
(Supplement, proof of `prop:two-minima`). -/
private theorem norm_sub_le_of_quadratic_error {P Q : ℂ} {F H : Mat} {K D a E : ℝ}
    (hP : ‖P - (((a ^ 2 * hs F) ^ 2 / 2 : ℝ) : ℂ)‖ ≤ K * D ^ 4)
    (hQ : ‖Q - (((a ^ 2 * hs H) ^ 2 / 2 : ℝ) : ℂ)‖ ≤ K * D ^ 4)
    (hF : a ^ 2 * hs F ≤ 2 * D) (hH : a ^ 2 * hs H ≤ 2 * D)
    (hFH : a ^ 2 * ‖F - H‖ ≤ E) : ‖P - Q‖ ≤ 2 * K * D ^ 4 + 2 * D * E := by
  have hF₀ := mul_nonneg (sq_nonneg a) (hs_nonneg F)
  have hH₀ := mul_nonneg (sq_nonneg a) (hs_nonneg H)
  have hb (X Y : Mat) : hs X - hs Y ≤ ‖X - Y‖ := by
    have h := hs_add_le (X - Y) Y
    rw [sub_add_cancel] at h
    linarith only [h, hs_le_opNorm (NeZero.pos N) (X - Y)]
  have h : |a ^ 2 * hs F - a ^ 2 * hs H| ≤ E := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg a)]
    refine (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, hb F H⟩) (sq_nonneg a)).trans hFH
    rw [norm_sub_rev]
    linarith only [hb H F]
  set p := a ^ 2 * hs F
  set q := a ^ 2 * hs H
  have hmid : ‖((p ^ 2 / 2 : ℝ) : ℂ) - ((q ^ 2 / 2 : ℝ) : ℂ)‖ ≤ 2 * D * E := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_div, sq_sub_sq,
      abs_div, abs_mul, abs_of_nonneg (add_nonneg hF₀ hH₀), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum : p + q ≤ 4 * D := by linarith
    linarith only [mul_le_mul hsum h (abs_nonneg _) ((add_nonneg hF₀ hH₀).trans hsum)]
  rw [norm_sub_rev] at hQ
  exact (norm_sub_le_norm_sub_add_norm_sub P _ Q).trans
    ((add_le_add hP ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add hmid hQ))).trans_eq (by ring))

omit [NeZero N] in
/-- The average of the differences from the rescaled fine actions is the block
bracket (Supplement, proof of `prop:two-minima`). -/
theorem CubeGrid.norm_blockBracket_le [NeZero n] (g : CubeGrid n)
    {U : Config N n} {V : Config N g.num} {μ ν : Fin 4} {y : Site g.num} {B : ℝ}
    (h : ∀ x ∈ g.sites y,
      ‖actionTerm V μ ν y - (g.side : ℂ) ^ 4 * actionTerm U μ ν x‖ ≤ B) :
    ‖g.blockBracket V U μ ν y‖ ≤ B := by
  have H := norm_sum_le_of_le (g.sites y) (n := fun _ ↦ B) h
  rw [sum_sub_distrib, sum_const, ← mul_sum, sum_const, g.card_sites,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_pow, ← mul_sub, norm_mul,
    norm_pow, Complex.norm_natCast] at H
  exact le_of_mul_le_mul_left H (by have := g.side_pos; positivity)

/-- The coarse plaquette is at most twice the scaled fine bound, and the curvature
error is quadratic (Supplement, `lem:average-curvature`). -/
private theorem exists_coarse_plaquette_bounds [CompactSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n L : ℕ} [NeZero n] [NeZero L], Odd L →
      2 * L + 2 ≤ L * n → ∀ (X : GField G (L * n)) (a : ℝ) (y : Site n) (μ ν : Fin 4)
      {D : ℝ}, 0 ≤ D → D ≤ c →
      PlaqBoundHS X.toConfig (boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) μ ν))
        (D / L ^ 2) →
      hs ((plaq (blockAverage G hr L X).toConfig μ ν y : Mat) - 1) ≤ 2 * D ∧
      a ^ 2 * ‖curv a hG (blockAverage G hr L X).toConfig μ ν y -
        meanCurv a hG L X.toConfig μ ν y‖ ≤ C * D ^ 2 := by
  obtain ⟨C, hC, H⟩ := exists_norm_curv_blockAverage_sub_meanCurv_le hr hG
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have := hr.pos
  have := regAvgConst_pos G
  refine ⟨min (regAvgConst G) (min (r / (Real.sqrt N * 4)) (1 / (2 ^ 27 * N))),
    C, by positivity, hC, ?_⟩
  intro n L _ _ hL hn X a y μ ν D hD hc hP
  obtain ⟨hc₁, hc₂, hc₃⟩ := by simpa only [le_min_iff] using hc
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hα : 0 ≤ D / (L : ℝ) ^ 2 := by positivity
  have e : (L : ℝ) ^ 2 * (D / L ^ 2) = D := by field_simp
  have e' : (L : ℝ) ^ 4 * (D / L ^ 2) ^ 2 = D ^ 2 := by field_simp
  constructor
  · have h := plaqDev_blockAverage_le hr hL hn X hα (by rw [mul_comm, e]; exact hc₁)
      (by rw [mul_assoc, e, ← mul_assoc]; exact (le_div_iff₀' (by positivity)).mp hc₂)
      y μ ν hP
    rw [coe_plaqDev, e, mul_assoc (2 ^ 27 * (N : ℝ)), e'] at h
    rw [le_div_iff₀' (by positivity)] at hc₃
    exact h.trans (by linarith only [mul_le_mul_of_nonneg_right hc₃ hD])
  · have h := H hL hn X a y μ ν hα hP
    rwa [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc C, e'] at h

variable [CompactSpace G.carrier]

/-- **The blocking artefact at one plaquette** (Supplement, proof of
`prop:two-minima`). Here `a` is the coarse spacing and `s` the observation scale.
Only the plaquettes of `Δ(p')` are tested. The reference `Z` is arbitrary. -/
theorem exists_norm_blockBracket_le (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n L : ℕ} [NeZero n] [NeZero L] (hL : Odd L),
      2 * L + 2 ≤ L * n → ∀ {a s τ ω : ℝ}, 0 < a → a ≤ s → 0 ≤ τ → τ ≤ c → 0 ≤ ω →
      ∀ (X : GField G (L * n)) (y : Site n) {μ ν : Fin 4}, μ ≠ ν →
      PlaqBoundHS X.toConfig (boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) μ ν))
        (τ * (a / s) ^ 2 / L ^ 2) →
      ∀ {Z : Mat}, (∀ z,
        (∀ σ, AxialReference.rep (scaleSite L y) (L / 2) z σ ≤ 3 * (L / 2 : ℕ) + 1) →
        s ^ 2 * ‖Ad (uG X.toConfig (scaleSite L y) (L / 2) z)
          (curv ((a : ℂ) / L) hG X.toConfig μ ν z) - Z‖ ≤ ω) →
      ‖(CubeGrid.ofSide L n hL).blockBracket (blockAverage G hr L X).toConfig
          X.toConfig μ ν y‖ ≤ C * (τ * ω * (a / s) ^ 4 + τ ^ 3 * (a / s) ^ 6) := by
  obtain ⟨c₁, K, hc₁, hK, H⟩ := exists_scaled_actionTerm_bound hr hG
  obtain ⟨c₂, C, hc₂, hC, H'⟩ := exists_coarse_plaquette_bounds hr hG
  refine ⟨min c₁ (min c₂ 1), 2 * K + 2 * C + 4, by positivity, by positivity, ?_⟩
  intro n L _ _ hL hn a s τ ω ha has hτ hc hω X y μ ν hμν hP Z hZ
  have hs₀ := ha.trans_le has
  have hL₀ : (1 : ℝ) ≤ L := by exact_mod_cast hL.pos
  set D := τ * (a / s) ^ 2
  have hD : 0 ≤ D := by positivity
  have hDc : D ≤ min c₁ (min c₂ 1) :=
    (mul_le_of_le_one_right hτ (pow_le_one₀ (by positivity) ((div_le_one hs₀).2 has))).trans hc
  obtain ⟨hd₁, hd₂, hd₃⟩ := by simpa only [le_min_iff] using hDc
  obtain ⟨hV, hmean⟩ := H' hL hn X a y μ ν hD hd₂ hP
  obtain ⟨hF, hA⟩ := H (blockAverage G hr L X) μ ν y (b := a) (q := 1) ha le_rfl
    (by rw [one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]) hd₁ (by rwa [one_mul])
  rw [Complex.ofReal_one, one_pow, one_mul] at hA
  have hbar := norm_meanCurv_sub_le (X := X.toConfig) (y := y) hL hn a hG hμν
    (Z := Z) (ω := ω / s ^ 2) fun z hz ↦
      (le_div_iff₀' (by positivity)).2 (hZ z hz)
  apply CubeGrid.norm_blockBracket_le
  intro x hx
  have hxy : blockSite L n x = y := CubeGrid.mem_sites.mp hx
  have h2n : 2 ≤ n := (Nat.lt_of_mul_lt_mul_left (a := L) (by omega) : 2 < n).le
  have hm := bm_blockSite hL h2n x
  rw [hxy] at hm
  have hi := plaqIn_translate (y₀ := scaleSite L y) hμν hm (i := 0) (j := 0)
    (by omega) (by omega)
  simp only [zero_smul, add_zero, StraightExtension.ofs_rep] at hi
  have hb : (L : ℝ) ^ 2 * ‖(a : ℂ) / L‖ ^ 2 = a ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, Complex.norm_natCast]
    field_simp
  obtain ⟨hJ, hB⟩ := H X μ ν x ha (one_le_pow₀ hL₀) hb hd₁
    (((le_div_iff₀' (by positivity)).1 (hP μ ν x hi)).trans (by linarith))
  rw [Complex.ofReal_pow, Complex.ofReal_natCast, ← pow_mul] at hB
  let u := uG X.toConfig (scaleSite L y) (L / 2) x
  have hu : (u : Mat) ∈ unitaryGroup (Fin N) ℂ := hol_isU X.isGField_toConfig.gauge _
  rw [← SFBounds.hs_Ad_unitary hu] at hB hJ
  refine (norm_sub_le_of_quadratic_error hA hB hF hJ
    (E := C * D ^ 2 + 2 * (a / s) ^ 2 * ω) ?_).trans ?_
  · have hxZ := (le_div_iff₀' (by positivity : 0 < s ^ 2)).2
      (hZ x fun σ ↦ by have := (hm σ).2; omega)
    rw [norm_sub_rev] at hxZ
    have hd := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hbar hxZ)
    refine (mul_le_mul_of_nonneg_left
      (norm_sub_le_norm_sub_add_norm_sub _ (meanCurv a hG L X.toConfig μ ν y) _)
      (sq_nonneg a)).trans ?_
    rw [mul_add]
    exact add_le_add hmean ((mul_le_mul_of_nonneg_left hd (sq_nonneg a)).trans_eq
      (by rw [div_pow]; ring))
  · have h4 := pow_le_pow_of_le_one hD hd₃ (by decide : 3 ≤ 4)
    have hb := mul_le_mul_of_nonneg_left h4 hK.le
    have hw : 0 ≤ D * (a / s) ^ 2 * ω := by positivity
    have hd : 0 ≤ D ^ 3 := by positivity
    unfold D at *
    linarith only [hb, mul_nonneg hK.le hw, mul_nonneg hC.le hw, hd]

/-- The exponent after inserting a Hölder oscillation in the bracket estimate
(Supplement, `prop:two-minima` and `lem:localised-artefact`). -/
private theorem holder_bracket_le {C τ t β K : ℝ} (hC : 0 ≤ C) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (ht : 0 < t) (ht₁ : t ≤ 1) (hβ : β ≤ 1) :
    C * (τ * (K * τ * t ^ β) * t ^ 4 + τ ^ 3 * t ^ 6) ≤
      C * (K + 1) * τ ^ 2 * t ^ (4 + β) := by
  have h₂ : t ^ (2 : ℕ) ≤ t ^ β := by
    refine (pow_le_of_le_one ht.le ht₁ two_ne_zero).trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_ge ht ht₁ hβ
  have h₃ := pow_le_pow_of_le_one hτ hτ₁ (by decide : 2 ≤ 3)
  have h := mul_le_mul h₃ h₂ (sq_nonneg _) (sq_nonneg _)
  rw [add_comm (4 : ℝ), ← Nat.cast_ofNat (R := ℝ) (n := 4), Real.rpow_add_natCast ht.ne']
  linarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C * t ^ 4)]

/-! ### Localisation -/

open Transports

/-- On a torus of side at least three, the only shortest path to a positive
neighbour is the corresponding single bond. Used for Supplement `lem:localised-artefact`. -/
theorem eq_singleton_of_isShortest_add_unit [NeZero n] (hn : 2 < n) {x : Site n} {μ : Fin 4}
    {γ : List (Bond n)} (hγ : IsShortest x (x + unit n μ) γ) : γ = [⟨x, μ, true⟩] := by
  have hd : d1 x (x + unit n μ) = 1 :=
    le_antisymm (d1_plus (⟨x, μ, true⟩ : Bond n))
      (d1_pos (add_unit_ne (by omega) x μ).symm)
  obtain ⟨hp, he, hl⟩ := hγ
  obtain ⟨⟨y, ν, s⟩, rfl⟩ := List.length_eq_one_iff.mp (hl.trans hd)
  obtain ⟨rfl, -⟩ := hp
  have : Fact (1 < n) := ⟨by omega⟩
  change (⟨y, ν, s⟩ : Bond n).plus = y + unit n μ at he
  have hν : μ = ν := by
    by_contra h
    have h1 := congrFun he μ
    cases s <;> simp [Bond.plus, unit, Pi.single_eq_of_ne h] at h1
  subst ν
  cases s
  · have h1 := congrFun he μ
    simp only [Bond.plus, Bool.false_eq_true, ↓reduceIte, Pi.sub_apply, Pi.add_apply,
      unit, Pi.single_eq_same, sub_eq_add_neg, add_right_inj] at h1
    have h2 : (↑(2 : ℕ) : ZMod n) = 0 := by
      push_cast
      linear_combination -h1
    have := ZMod.val_natCast_of_lt hn
    rw [h2, ZMod.val_zero] at this
    contradiction
  · rfl

/-- **The localised blocking artefact** (Supplement, `lem:localised-artefact` and
`eq:localised-artefact`). The weight can be any localised weight with derivative
constant `Λ`, in particular that of a step cube. Only plaquettes within four coarse
spacings of its support and Hölder pairs within two spacings are needed.
One shortest path per pair suffices, by summing the one-bond estimates along
the axial path of length at most `6L`. -/
theorem exists_norm_localised_artefact_le (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} [NeZero L] (hL : Odd L) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n : ℕ} [NeZero n], 2 * L + 2 ≤ L * n →
      ∀ {b s M ρ β : ℝ}, 0 < b → L * b ≤ s → 1 ≤ M → 0 ≤ ρ → ρ ≤ c → 0 ≤ β → β ≤ 1 →
      ∀ {w : Site (L * n) → ℝ}, IsLocalisedWeight b (M * s) (Λ / (M * s)) w →
      ∀ X : GField G (L * n),
      (∀ y, w y ≠ 0 → PlaqBoundHS X.toConfig {z | dinf z y ≤ 4 * L} (ρ * (b / s) ^ 2)) →
      (∀ y, w y ≠ 0 → ∀ μ ν, μ ≠ ν → ∀ x z, dinf x y ≤ 2 * L → dinf z y ≤ 2 * L →
        b * d1 x z ≤ s → ∃ γ, IsShortest x z γ ∧
          s ^ 2 * ‖Ad (X.toConfig.hol γ) (curv b hG X.toConfig μ ν z) -
            curv b hG X.toConfig μ ν x‖ ≤ ρ * (b * d1 x z / s) ^ β) →
      ‖weightedAction (fun y ↦ w (scaleSite L y)) (blockAverage G hr L X).toConfig -
        weightedAction w X.toConfig‖ ≤ C * M ^ 4 * ρ ^ 2 * (L * b / s) ^ β := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_blockBracket_le hr hG
  have hL₀ : (1 : ℝ) ≤ L := by exact_mod_cast hL.pos
  refine ⟨min c 1, 4 ^ 4 * (6 * (C * (6 * L + 1)) + 3 / 2 * Λ), by positivity,
    by positivity, ?_⟩
  intro n _ hn b s M ρ β hb hsM hM hρ hcρ hβ hβ₁ w hw X hp hF
  have hLpos := hL.pos
  have ha : 0 < L * b := by positivity
  have hs := ha.trans_le hsM
  have hb₁ := le_mul_of_one_le_left hb.le hL₀
  let g := CubeGrid.ofSide L n hL
  have eg : g.centre = scaleSite L (n := n) := funext (CubeGrid.centre_ofSide hL)
  rw [← eg]
  refine hw.norm_artefact_le_of_blockBracket_le (g := g) (B := C * (6 * L + 1)) hb hsM hM
    hΛ (by positivity) hβ₁ ?_ ?_
  · intro x hx μ ν _
    refine ⟨plaq_mem_unitary X.isGField_toConfig.gauge μ ν x, ?_⟩
    obtain ⟨y, hy, hd⟩ : ∃ y, w y ≠ 0 ∧ dinf x y ≤ L := by
      by_cases h : w x = 0
      · rw [h] at hx
        exact ⟨_, hx, (mem_siteBox.mp (g.mem_sites_cubeOf x)).trans
          (by change (L - 1) / 2 ≤ L; omega)⟩
      · exact ⟨x, h, by simp⟩
    have hsuc (z : Site (L * n)) (κ : Fin 4) :
        dinf (z + unit _ κ) y ≤ 1 + dinf z y :=
      (dinf_triangle _ z y).trans (Nat.add_le_add_right (dinf_add_unit z κ) _)
    have := hsuc x μ
    have := hsuc x ν
    have := hsuc (x + unit _ μ) ν
    exact hp y hy μ ν x ⟨by change dinf x y ≤ _; omega, by change dinf _ y ≤ _; omega,
      by change dinf _ y ≤ _; omega, by change dinf _ y ≤ _; omega⟩
  intro y hy μ ν hμν
  change Site n at y
  rw [eg] at hy
  obtain ⟨hcρ, hρ₁⟩ := le_min_iff.mp hcρ
  refine le_trans ?_ (holder_bracket_le (K := 6 * L) hC.le hρ hρ₁ (div_pos ha hs)
    ((div_le_one hs).mpr hsM) hβ₁)
  refine H hL hn ha hsM hρ hcρ (by positivity) X y hμν.ne ?_
    (Z := curv b hG X.toConfig μ ν (scaleSite L y)) ?_
  · have e : ρ * (L * b / s) ^ 2 / L ^ 2 = ρ * (b / s) ^ 2 := by field_simp
    rw [e]
    have hbox {z} (hz : z ∈ boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) μ ν)) :
        dinf z (scaleSite L y) ≤ 4 * L := (dinf_le_of_mem_boxR hL hn hz).trans (by omega)
    exact fun i j z hz ↦ hp _ hy i j z
      ⟨hbox hz.1, hbox hz.2.1, hbox hz.2.2.1, hbox hz.2.2.2⟩
  intro z hz
  rw [Complex.ofReal_mul, Complex.ofReal_natCast,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hLpos.ne')]
  set y₀ : Site (L * n) := scaleSite L y
  obtain ⟨hlen, hsites⟩ := length_stair_rep_le hz
  obtain ⟨hpath, hend⟩ := chain_endpt_stair y₀ (AxialReference.rep y₀ (L / 2) z) [0, 1, 2, 3] 0
  rw [ofs_zero, zero_add, offs_perm _ (List.Perm.refl _), StraightExtension.ofs_rep,
    SFBounds.endpt_eq_pend] at hend
  rw [ofs_zero] at hpath
  rw [Nat.two_mul_div_two_add_one_of_odd hL] at hlen
  have h := path_cov_sum X.isGField_toConfig.gauge (curv b hG X.toConfig μ ν)
    (X := {x | dinf x y₀ ≤ 3 * (L / 2) + 1}) (c := ρ * (L * b / s) ^ β / s ^ 2)
    (by
      intro κ x hx hx'
      have hd : d1 x (x + unit _ κ) ≤ 1 := d1_plus (⟨x, κ, true⟩ : Bond (L * n))
      have hb' : b * d1 x (x + unit _ κ) ≤ L * b :=
        (mul_le_of_le_one_right hb.le (by exact_mod_cast hd)).trans hb₁
      obtain ⟨γ, hγ, h⟩ := hF _ hy μ ν hμν.ne x (x + unit _ κ)
        (le_trans hx (by omega)) (le_trans hx' (by omega)) (hb'.trans hsM)
      rw [eq_singleton_of_isShortest_add_unit (by omega) hγ,
        show X.toConfig.hol [⟨x, κ, true⟩] = X.toConfig κ x from mul_one _] at h
      rw [le_div_iff₀' (by positivity)]
      exact h.trans (by gcongr)) (RetainedSmallField.chain_isPath' hpath) hsites
  rw [hend] at h
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg s)).trans ?_
  have hlen' := (Nat.cast_le (α := ℝ)).mpr hlen
  push_cast at hlen'
  rw [mul_left_comm, mul_div_cancel₀ _ (by positivity), mul_assoc (6 * (L : ℝ))]
  exact mul_le_mul_of_nonneg_right hlen' (by positivity)

/-! ### The layers of the minimiser -/

omit [NeZero N] in
/-- Summation over the layers in Supplement `prop:two-minima`. The six parallel
orientations contribute a factor six and each layer point counts `L^(4j)` sites. -/
theorem norm_action_sub_le_of_blockBracket_le {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} (D : DomainSeq S e he R) {V : Config N S.size} {X : Config N (S.L * S.size)}
    {B β : ℝ} (H : ∀ y μ ν, μ < ν →
      ‖(CubeGrid.ofSide S.L S.size S.odd_L).blockBracket V X μ ν y‖ ≤
        B * (S.spacing 0 / S.spacing (D.toDomSeq.sc y)) ^ (4 + β)) :
    ‖action V - action X‖ ≤ 6 * B * ∑ j : Fin (S.k + 1),
      (#(D.layer j (Nat.le_of_lt_succ j.isLt)) : ℝ) * (S.spacing 0 / S.spacing j) ^ β := by
  let g := CubeGrid.ofSide S.L S.size S.odd_L
  have he := g.weightedAction_sub_eq_block_sum_add 1 1 V X
  change weightedAction 1 V - weightedAction 1 X = _ at he
  rw [weightedAction_one, weightedAction_one, show g.blockConst (1 : Site g.num → ℝ) = 1
    from rfl, sub_self,
    show weightedAction 0 X = 0 by simp [weightedAction, plaquetteAction], add_zero] at he
  simp only [Pi.one_apply, Complex.ofReal_one, one_mul] at he
  let j : Site S.size → Fin (S.k + 1) := fun x ↦ ⟨_, Nat.lt_succ_of_le (D.toDomSeq.sc_le x)⟩
  rw [he, Finset.mul_sum]
  let f (x : Site S.size) := ∑ μ, ∑ ν, if μ < ν then g.blockBracket V X μ ν x else 0
  change ‖∑ x, f x‖ ≤ _
  rw [← sum_fiberwise univ j]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
  have hi := Nat.le_of_lt_succ i.isLt
  have hset : univ.filter (fun x ↦ j x = i) = (S.cells i hi).unionSites (D.layer i hi) := by
    ext x
    rw [D.unionSites_layer, D.mem_sdiff_iff_eq_sc, mem_filter, and_iff_right (mem_univ _),
      Fin.ext_iff, eq_comm]
  refine (norm_sum_le_of_le _ (n := fun _ ↦
    6 * (B * (S.spacing 0 / S.spacing i) ^ (4 + β))) fun x hx ↦ ?_).trans_eq ?_
  · have hj : D.toDomSeq.sc x = i.val := congrArg Fin.val (mem_filter.mp hx).2
    simpa using norm_sum_positive_plaquettes_le (univ : Finset Unit)
      (F := fun _ μ ν ↦ g.blockBracket V X μ ν x)
      (C := B * (S.spacing 0 / S.spacing i) ^ (4 + β)) (by simp)
      (fun _ _ μ ν h ↦ hj ▸ H x μ ν h)
  · have ha := S.spacing_pos 0
    have hL := S.L_pos
    have hdiv : (S.L : ℝ) ^ i.val * (S.spacing 0 / S.spacing i) = 1 := by
      rw [S.spacing_eq_pow_mul i]
      field_simp
    have ht := div_pos ha (S.spacing_pos i)
    rw [sum_const, nsmul_eq_mul, hset, CubeGrid.card_unionSites, S.cells_side, add_comm (4 : ℝ),
      ← Nat.cast_ofNat (R := ℝ) (n := 4), Real.rpow_add_natCast ht.ne']
    push_cast
    linear_combination 6 * B * (#(D.layer i hi) : ℝ) * (S.spacing 0 / S.spacing i) ^ β *
      (congrArg (· ^ 4) hdiv)

/-- **The second bound of Supplement `eq:two-minima`**, for a minimiser of run B
with equal data. The threshold on the choice of the minimiser constants is that
of `lem:minimiser-near-point`. Once chosen, they determine the smallness and bound
uniformly in both sequences and the data. The lower exponent of the first bound
is unnecessary. -/
theorem exists_norm_action_average_sub_le_of_isMinimal [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 5 ≤ L)
    {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ m₀ : ℕ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → m₀ ≤ K.eM₁ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {S S' : Scales} {h : S.IsShift S'} {e : ℕ} {he : e ≤ S.mT} {he' : e ≤ S'.mT}
        {R : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S' e he' R}, D.IsShift h D' →
      ∀ {V : Data G S} {ε : ℝ}, K.EqualData hr D V ε → ε ≤ c →
      ∀ (X₀ : GField G (S'.cellNum 0)) {U : SupportField G univ},
        IsMinimal hr D' univ hG K.a₀v (V.shift h X₀) U →
        ‖action (h.average hr (U.extend 1)).toConfig - action (U.extend 1).toConfig‖ ≤
          C * ε ^ 2 * ∑ j : Fin (S.k + 1),
            (#(D.layer j (Nat.le_of_lt_succ j.isLt)) : ℝ) * (S.spacing 0 / S.spacing j) ^ β := by
  obtain ⟨m₀, c₀, B, hc₀, hB, Hnear⟩ := exists_boxFrame_near_of_isMinimal hG hL
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_blockBracket_le hr hG
  refine ⟨m₀, fun K hK hm ↦ ?_⟩
  let M := K.R₂ * K.M₁
  have hM : 3 ≤ M := by
    have := Nat.le_mul_of_pos_left K.M₁ K.R₂_pos
    exact (by norm_num : 3 ≤ 10).trans (K.ten_le_M₁.trans this)
  have hL₀ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hM₀ : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  let P := (L : ℝ) ^ 2 * M * K.B₃
  let A := 96 * B β + 2 ^ 10 * Real.sqrt N * B (1 / 2)
  have hP : 0 < P := by unfold P; have := K.B₃_pos; positivity
  have hB₂ := hB (1 / 2)
  have hA : 0 ≤ A := by unfold A; have := hB β; positivity
  refine ⟨min (min c₀ c) (min 1 (1 / (48 * (B (1 / 2) + 1)))) / P,
    6 * (C * (A + 1)) * P ^ 2, by positivity, by positivity, ?_⟩
  intro S S' h e he he' R D D' hD V ε E hε X₀ U hU
  have := E.neZero_R
  have hα := mul_nonneg K.B₃_nonneg E.nonneg
  set σ := (M : ℝ) * (K.B₃ * ε)
  set τ := P * ε
  have hσ : 0 ≤ σ := by positivity
  have eτ : τ = (L : ℝ) ^ 2 * σ := by unfold τ P σ; ring
  have hστ : σ ≤ τ := (le_mul_of_one_le_left hσ (one_le_pow₀ hL₀)).trans_eq eτ.symm
  have hτ := hσ.trans hστ
  obtain ⟨⟨h₀, hcτ⟩, h₁, h₂⟩ := by simpa only [le_min_iff] using (le_div_iff₀' hP).mp hε
  have hb : B (1 / 2) * σ ≤ 1 / 48 := by
    rw [le_div_iff₀' (by positivity)] at h₂
    linarith only [h₂, hτ, mul_le_mul_of_nonneg_left hστ hB₂]
  have hreg := (E.minimalOrbit_shift hK h).mem_regularFields_of_isMinimal E.nonneg E.le_a₁v
    ((hD.isRegularData_shift_univ_iff hr X₀ V).2 E.isRegularData) hU
  have hR : 5 * S.L ≤ R * S.L ^ e := by
    rw [E.L_eq]
    exact Nat.mul_le_mul (by have := E.le_R; omega)
      ((Nat.le_mul_of_pos_right L (by change 0 < M; omega)).trans E.L_mul_le)
  rw [← action_cast h.size_eq (U.extend 1).toConfig, ← GField.toConfig_cast,
    h.average_def, mul_assoc _ (P ^ 2), ← mul_pow, mul_assoc 6]
  apply norm_action_sub_le_of_blockBracket_le D
  intro y μ ν hμν
  change Site S.size at y
  let j := D.toDomSeq.sc y
  obtain ⟨v, F, hF⟩ := (Hnear hK hm E (hστ.trans h₀)).2 hD X₀ hU
    ((scaleSite S.L y).cast h.size_eq.symm)
  rw [hD.sc_cast_scaleSite] at hF
  have h3 : 3 * S.L ≤ M * S'.L ^ (j + 1) := by
    rw [h.L_eq]
    exact Nat.mul_le_mul hM (Nat.le_self_pow (by omega) _)
  obtain ⟨Z, hZ⟩ := ((hF β hβ hβ₁).mono (siteBox_mono _ h3)).exists_norm_Ad_uG_curv_cast_sub_le
    h hG ((hF (1 / 2) (by norm_num) (by norm_num)).mono (siteBox_mono _ h3))
    hβ.le hβ₁.le (mul_nonneg (hB β) hσ) hb μ ν
  have ha := S.spacing_pos 0
  have hs := S.spacing_pos j
  refine le_trans ?_ (holder_bracket_le (K := A) hC.le hτ h₁ (div_pos ha hs)
    (S.spacing_zero_div_le_one j) hβ₁.le)
  refine H S.odd_L (S.two_mul_L_add_two_le (Nat.zero_le _)) ha (S.spacing_monotone j.zero_le)
    hτ hcτ (by positivity) _ y hμν.ne ?_ (Z := Z) ?_
  · have hp := plaqBoundHS_cast_of_mem_regularFields hD hα (X := U.extend 1)
      (by rwa [SupportField.restrict_extend]) hR y
    have hbox {z} (hz : z ∈ boxR (scaleSite S.L y) (loD (S.L / 2)) (hiD (S.L / 2) μ ν)) :
        dinf z (scaleSite S.L y) ≤ 5 * S.L :=
      (dinf_le_of_mem_boxR S.odd_L (S.two_mul_L_add_two_le (Nat.zero_le _)) hz).trans (by
        have := S.L_pos
        omega)
    intro i k z hz
    refine (hp i k z ⟨hbox hz.1, hbox hz.2.1, hbox hz.2.2.1, hbox hz.2.2.2⟩).trans ?_
    rw [eτ, E.L_eq, mul_assoc ((L : ℝ) ^ 2), mul_div_cancel_left₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hα hM₀) (sq_nonneg _)
  · intro z hz
    refine (hZ z hz).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hsq := pow_le_of_le_one (mul_nonneg hB₂ hσ) (by linarith : B (1 / 2) * σ ≤ 1)
      two_ne_zero
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hστ hA)
    unfold A
    linarith only [mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 ^ 10 * Real.sqrt N)]

end CoreLean.WilsonLoop
