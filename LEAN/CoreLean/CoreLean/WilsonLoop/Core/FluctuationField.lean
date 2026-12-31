module

public import CoreLean.WilsonLoop.Core.BondDivergence
public import CoreLean.WilsonLoop.Core.FluctuationFieldBound
public import CoreLean.WilsonLoop.Core.L1Dist
public import CoreLean.WilsonLoop.Core.LandauLiftSymbol
public import CoreLean.WilsonLoop.Core.LandauOperatorsOne
public import CoreLean.WilsonLoop.Core.ScalesDilation

/-!
# The fluctuation field at the trivial configuration, on the lattice

For a field `A` of the fine lattice with values in `𝔤` the field `Y = 𝔊(1)∂^*∂A`, `𝔊` the
fluctuation covariance of the full sequence of the order `p`, has the average `Q_pY = 0`, and
`A - Y` is critical for `⟨∂A, ∂A⟩` under its average. So `A - Y` is, up to a gradient, the minimiser
under the average of `A` (Core `eq:response-identity`). `Y` depends on `A` through `∂^*∂A` only and
decays away from its support, by Core `prop:divergence-operators` (iv).

## Main statements

* `CoreLean.WilsonLoop.dStarD_oneC_valForm`: `D^*D` at `1` in lattice units.
* `CoreLean.WilsonLoop.exists_fluctuationField_of_le_cellNum`: the field `Y` and its bounds, with
  constants which depend on `L`, `G` and the Hölder exponent only, if the lattice `T^{(p)}` has at
  least `n₀` points per side.
* `CoreLean.WilsonLoop.exists_fluctuationField`: the same for `m_𝕋 ≥ m₀`, for all levels `p ≤ k`.
* `CoreLean.WilsonLoop.Scales.IsDilation.levelAverage_formCast`: the averages in two readings of the
  same lattices.

## Implementation notes

* The operators of the level `p` do not see the levels above `p`, so what has to be large is
  `T^{(p)}`, and not the torus in the units of the last level, `ℓ_𝕋 = 2L^{m_𝕋}`.  The operators of
  Core `prop:divergence-operators` are upstream's, which ask `m_𝕋 ≥ m₀`; they are applied to the
  scales with `p` steps on the same fine lattice (`Scales.IsDilation`).

## References

* Core `prop:divergence-operators` (iv), `eq:divergence-fluctuation`, `def:fluctuation-propagator`,
  `eq:response-identity`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SequenceAverages SequenceIndex PairConcrete WalkLocal GaugeGroup Blocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {G : GaugeGroup N}

/-- **`D^*D` at `1` is `a⁻²` times the divergence of the curvature** (Core `def:differences`). -/
theorem dStarD_oneC_valForm {n : ℕ} [NeZero n] (a : ℂ) {hG : G.LieInput}
    (A : Fin 4 × Site n → LieSpace hG) (μ : Fin 4) (x : Site n) :
    dStarD a RelativeAverage.oneC (valForm hG A) μ x = a⁻¹ ^ 2 • LieSpace.val
      (bondDivergence (LieSpace hG) (fun b ↦ bondCurvature A b.1 μ b.2) x) := by
  have h (ν : Fin 4) : (if ν ≠ μ then Dbw a RelativeAverage.oneC ν
      (D1 a RelativeAverage.oneC (valForm hG A) ν μ) x else 0) = a⁻¹ ^ 2 • LieSpace.val
        (bondCurvature A ν μ (x - Pi.single ν 1) - bondCurvature A ν μ x) := by
    split_ifs with hν
    · have hv : (RelativeAverage.oneC (N := N) (n := n)).val ⟨x, ν, false⟩ = 1 := by
        simp [Config.val, RelativeAverage.oneC]
      rw [Dbw, hv, Ad_one, D1_oneC_valForm, D1_oneC_valForm, ← smul_sub, smul_smul, map_sub, sq,
        unit]
    · rw [not_not] at hν
      subst hν
      simp
  rw [dStarD_apply, Ds2, Finset.sum_congr rfl fun ν _ ↦ h ν, ← Finset.smul_sum, ← map_sum,
    bondDivergence_apply]

/-- The size of `D^*DA` at `1` in the units of a lattice of the spacing `a`. -/
private theorem norm_dStarD_oneC_valForm_formCast_le [NeZero N] {n n' : ℕ} [NeZero n] [NeZero n']
    (h : n = n') {a : ℝ} (ha : 0 < a) {hG : G.LieInput} {t : ℝ} (ht : 0 ≤ t)
    (A : Fin 4 × Site n → LieSpace hG) {μ : Fin 4} {x : Site n'} {M : ℝ}
    (hM : t * ‖bondDivergence (LieSpace hG) (fun b ↦ bondCurvature A b.1 μ b.2) (x.cast h.symm)‖ ≤
      M) :
    t * ‖dStarD (a : ℂ) RelativeAverage.oneC (valForm hG (formCast (LieSpace hG) h A)) μ x‖ ≤
      a⁻¹ ^ 2 * (√N * M) := by
  subst h
  rw [dStarD_oneC_valForm, norm_smul, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg ha.le]
  calc _ ≤ t * (a⁻¹ ^ 2 * (√N *
        ‖bondDivergence (LieSpace hG) (fun b ↦ bondCurvature A b.1 μ b.2) x‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (LieSpace.norm_val_le _)
          (by positivity)) ht
    _ = a⁻¹ ^ 2 * (√N * (t *
        ‖bondDivergence (LieSpace hG) (fun b ↦ bondCurvature A b.1 μ b.2) x‖)) := by ring
    _ ≤ _ := by gcongr; exact hM

/-- Bounds of a form in the units of a lattice of the spacing `a`, read in lattice units. -/
private theorem bounds_of_valForm_formCast [NeZero N] {n n' : ℕ} [NeZero n] [NeZero n']
    (h : n = n') {a : ℝ} (ha : 0 < a) {hG : G.LieInput} {ω : Site n → ℝ} (hω : ∀ x, 0 ≤ ω x)
    (Y : Fin 4 × Site n → LieSpace hG) {B C q M β : ℝ} {m : ℕ}
    (h₀ : ∀ (μ : Fin 4) (x : Site n'), ω (x.cast h.symm) *
      ‖valForm hG (formCast (LieSpace hG) h Y) μ x‖ ≤ B * (a * q) ^ 2 * (a⁻¹ ^ 2 * (C * M)))
    (h₁ : ∀ (ν μ : Fin 4) (x : Site n'), ω (x.cast h.symm) *
      ‖Dfw (a : ℂ) RelativeAverage.oneC ν (valForm hG (formCast (LieSpace hG) h Y) μ) x‖ ≤
        B * (a * q) * (a⁻¹ ^ 2 * (C * M)))
    (h₂ : ∀ (ν μ : Fin 4) (x x' : Site n'), d1 x x' ≤ m → ω (x.cast h.symm) *
      ‖Dfw (a : ℂ) RelativeAverage.oneC ν (valForm hG (formCast (LieSpace hG) h Y) μ) x' -
        Dfw (a : ℂ) RelativeAverage.oneC ν (valForm hG (formCast (LieSpace hG) h Y) μ) x‖ ≤
        B * (a * q) * (a⁻¹ ^ 2 * (C * M)) * ((d1 x x' : ℝ) / q) ^ β) :
    (∀ μ x, ω x * ‖Y (μ, x)‖ ≤ B * C * q ^ 2 * M) ∧
      (∀ ν μ x, ω x * ‖Y (μ, x + unit _ ν) - Y (μ, x)‖ ≤ B * C * q * M) ∧
      ∀ (ν μ : Fin 4) (x x' : Site n), d1 x x' ≤ m →
        ω x * ‖(Y (μ, x' + unit _ ν) - Y (μ, x')) - (Y (μ, x + unit _ ν) - Y (μ, x))‖ ≤
          B * C * q * M * ((d1 x x' : ℝ) / q) ^ β := by
  subst h
  have hle (X : LieSpace hG) : ‖X‖ ≤ ‖LieSpace.val X‖ := by
    rw [LieSpace.norm_eq_hs]
    exact hs_le_opNorm (NeZero.pos N) _
  have hD (ν μ : Fin 4) (x : Site n) : Dfw (a : ℂ) RelativeAverage.oneC ν
      (valForm hG (formCast (LieSpace hG) rfl Y) μ) x =
        (a : ℂ)⁻¹ • LieSpace.val (Y (μ, x + unit _ ν) - Y (μ, x)) := by
    rw [Dfw, RelativeAverage.oneC, Ad_one, map_sub]
    rfl
  have hn (X : LieSpace hG) : ‖(a : ℂ)⁻¹ • LieSpace.val X‖ = a⁻¹ * ‖LieSpace.val X‖ := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  simp only [hD, ← smul_sub, ← map_sub, hn] at h₁ h₂
  refine ⟨fun μ x ↦ ?_, fun ν μ x ↦ ?_, fun ν μ x x' hd ↦ ?_⟩
  · refine (mul_le_mul_of_nonneg_left (hle _) (hω x)).trans ((h₀ μ x).trans_eq ?_)
    field_simp
  · refine (mul_le_mul_of_nonneg_left (hle _) (hω x)).trans ?_
    refine le_of_mul_le_mul_left ?_ (inv_pos.2 ha)
    refine (Eq.trans_le ?_ (h₁ ν μ x)).trans_eq ?_
    · rw [Site.cast_rfl]
      ring
    · field_simp
  · refine (mul_le_mul_of_nonneg_left (hle _) (hω x)).trans ?_
    refine le_of_mul_le_mul_left ?_ (inv_pos.2 ha)
    refine (Eq.trans_le ?_ (h₂ ν μ x x' hd)).trans_eq ?_
    · rw [Site.cast_rfl]
      ring
    · field_simp

namespace Scales

variable {S S' : Scales}

/-- **The averages of two readings of the same lattices agree** (Core `def:operators`(i)): `Q_i` of
the fine lattice of `S'` is that of `S`, up to the transports of the forms. -/
theorem IsDilation.levelAverage_formCast (h : S.IsDilation S') (E : Type*) [AddCommGroup E]
    [Module ℝ E] {i : ℕ} (hi : i ≤ S.mT + S.k) (hi' : i ≤ S'.mT + S'.k)
    (A : Fin 4 × Site S.size → E) :
    S'.levelAverage E i hi' (formCast E h.size_eq A) =
      formCast E (h.cellNum_eq i) (S.levelAverage E i hi A) := by
  funext b
  have e : (S'.levelEmbedding i hi' b.2).cast h.size_eq.symm =
      S.levelEmbedding i hi (b.2.cast (h.cellNum_eq i).symm) := by
    obtain ⟨y, hy⟩ : ∃ y, y.cast (h.cellNum_eq i) = b.2 := ⟨b.2.cast (h.cellNum_eq i).symm, by simp⟩
    have := CubeGrid.centre_cast (g := S.grid i hi) (g' := S'.grid i hi') h.size_eq
      (by rw [grid_side, grid_side, h.L_eq]) (h.cellNum_eq i) y
    rw [← hy, levelEmbedding]
    refine (congrArg (Site.cast h.size_eq.symm) this).trans ?_
    simp [levelEmbedding]
  rw [levelAverage_apply, blockLineAverage_formCast, formCast_apply, levelAverage_apply,
    blockLineAverage_apply, blockLineAverage_apply, h.L_eq]
  simp only [Function.comp_apply, e]

end Scales

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- A fluctuation field `Y` of `A` at the trivial pair (Core `prop:divergence-operators` (iv),
`eq:divergence-fluctuation`). The constants are uniform over all weights of rate `r`. -/
structure IsFluctuationField {hG : G.LieInput} (S : Scales) (p : ℕ) (hp : p ≤ S.mT + S.k)
    (β C r : ℝ) (A Y : Fin 4 × Site S.size → LieSpace hG) : Prop where
  /-- The correction leaves the prescribed averages unchanged. -/
  average_eq_zero : S.levelAverage (LieSpace hG) p hp Y = 0
  /-- The corrected field is critical under variations with zero average. -/
  critical : ∀ δ, S.levelAverage (LieSpace hG) p hp δ = 0 →
    curvaturePairing (LieSpace hG) (A - Y) δ = 0
  /-- Weighted value, difference and Hölder bounds from the divergence of the curvature. -/
  bounds : ∀ ω : Site S.size → ℝ, SiteWeightOfRate ((S.L : ℝ) ^ p) r ω →
      ∀ M : ℝ, (∀ μ x, ω x *
        ‖bondDivergence (LieSpace hG) (fun b ↦ bondCurvature A b.1 μ b.2) x‖ ≤ M) →
      (∀ μ x, ω x * ‖Y (μ, x)‖ ≤ C * ((S.L : ℝ) ^ p) ^ 2 * M) ∧
      (∀ ν μ x, ω x * ‖Y (μ, x + unit _ ν) - Y (μ, x)‖ ≤ C * (S.L : ℝ) ^ p * M) ∧
      ∀ (ν μ : Fin 4) (x x' : Site S.size), d1 x x' ≤ S.L ^ p →
        ω x * ‖(Y (μ, x' + unit _ ν) - Y (μ, x')) - (Y (μ, x + unit _ ν) - Y (μ, x))‖ ≤
          C * (S.L : ℝ) ^ p * M * ((d1 x x' : ℝ) / (S.L : ℝ) ^ p) ^ β

/-- `exists_fluctuationField_of_le_cellNum` for `m_𝕋 ≥ m₀`. -/
private theorem exists_fluctuationField_of_le_mT (hG : G.LieInput) (L : ℕ) {β : ℝ} (hβ : 0 < β)
    (hβ₁ : β < 1) :
    ∃ C > 0, ∃ r > 0, ∃ m₀ : ℕ, ∀ S : Scales, S.L = L → m₀ ≤ S.mT → ∀ (p : ℕ) (hp : p ≤ S.k),
      ∀ A : Fin 4 × Site S.size → LieSpace hG, ∃ Y : Fin 4 × Site S.size → LieSpace hG,
        IsFluctuationField S p (hp.trans (Nat.le_add_left _ _)) β C r A Y := by
  obtain ⟨B, hB, r, hr, m₀, R₀, h⟩ := exists_fluctuationCovariance_oneC_le_of_isFull hG L hβ hβ₁
  obtain ⟨K, Mc, -, hK⟩ := exists_holdsAt_one hG L
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  refine ⟨B * √N, by positivity, r, hr, max (max m₀ Mc) 3, fun S hS hm p hp A ↦ ?_⟩
  subst hS
  have he : max m₀ Mc ≤ S.mT := (le_max_left _ _).trans hm
  let D : DomainSeq S (max m₀ Mc) he (max R₀ (2 * S.L) + 1) := DomainSeq.torus S _ he _ p hp
  have hF : D.toSeqDom.IsFull p := DomainSeq.isFull_toSeqDom_torus _
  have hL : 3 ≤ S.L := D.toSeqDom.three_le_L
  have hK₁ : K.HoldsAt hG D.toSeqDom RelativeAverage.oneC 0 := by
    rw [RelativeAverage.oneC_eq_one]
    exact hK _ rfl ((le_max_right m₀ Mc).trans
      (Nat.lt_pow_self (by change 1 < S.L; omega)).le)
  have hR : max R₀ (2 * S.L) + 1 = D.toSeqDom.R := rfl
  have hRM : 2 * D.toSeqDom.L ≤ D.toSeqDom.R * D.toSeqDom.L ^ D.toSeqDom.mM := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ (pow_pos D.toSeqDom.Lpos _))
    exact (le_max_right _ _).trans (Nat.le_succ _)
  have h16 : 16 ≤ ellT D.toSeqDom.L D.toSeqDom.mT := by
    have h₁ : (3 : ℝ) ^ 3 ≤ (S.L : ℝ) ^ S.mT := calc
      (3 : ℝ) ^ 3 ≤ (S.L : ℝ) ^ 3 := by gcongr; exact_mod_cast hL
      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ S.L))
        ((le_max_right _ _).trans hm)
    change 16 ≤ 2 * (S.L : ℝ) ^ S.mT
    linarith
  have ha := aC_ne D.toSeqDom
  have ha₀ := a0_pos D.toSeqDom
  -- the field `𝔊D^*DA` on the sites of the sequence
  let F := valForm hG (formCast (LieSpace hG) D.size_eq_N0 A)
  have hFlie (μ x) : F μ x ∈ G.lie := valForm_mem_lie _ μ x
  have hY := hK₁.fluctuationCovariance_dStarD_mem_lie hFlie
  obtain ⟨Y, hYF⟩ : ∃ Y, retainedFluctuationCovariance hG Set.univ RelativeAverage.oneC 0
      (dStarD (aC D.toSeqDom) RelativeAverage.oneC F) =
        valForm hG (formCast (LieSpace hG) D.size_eq_N0 Y) :=
    ⟨(formCast (LieSpace hG) D.size_eq_N0).symm (projForm hG _), by
      rw [LinearEquiv.apply_symm_apply, valForm_projForm_of_mem hY]⟩
  have hQ (A : Fin 4 × Site S.size → LieSpace hG) :
      Qseq D.toSeqDom (fun _ ↦ True)
        (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ))
        RelativeAverage.oneC (valForm hG (formCast (LieSpace hG) D.size_eq_N0 A)) =
      D.layerRows hG p (S.levelAverage (LieSpace hG) p (hp.trans (Nat.le_add_left _ _)) A) :=
    funext fun c ↦ D.Qseq_oneC_valForm_formCast A (hp.trans (Nat.le_add_left _ _)) (hF.scale_eq c)
  obtain ⟨hop, hg⟩ := hK₁.hasResponseOperators_oneC
  refine ⟨Y, D.layerRows_injective_of_isFull hF hp ?_, fun δ hδ ↦ ?_, fun ω hω M hM ↦ ?_⟩
  · rw [map_zero, ← hQ, ← hYF]
    exact Qseq_retainedFluctuationCovariance hop hRM (Or.inl rfl) hg _
  · have h₁ := hK₁.pairForm1_dStarD_fluctuation (A := F)
      (δ := valForm hG (formCast (LieSpace hG) D.size_eq_N0 δ))
      (fun μ x ↦ G.lie_subset_lieC (hFlie μ x))
      (fun μ x ↦ G.lie_subset_lieC (valForm_mem_lie _ μ x)) (by rw [hQ, hδ, map_zero])
    rw [hYF, pairForm1_valForm_dStarD_oneC _ hG ha, pairForm1_valForm_dStarD_oneC _ hG ha,
      curvaturePairing_formCast, curvaturePairing_formCast] at h₁
    have h₂ := mul_left_cancel₀ (pow_ne_zero 2 ha) h₁
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact_mod_cast h₂.symm
  · obtain ⟨h₀, h₁, h₂⟩ := h D.toSeqDom rfl (le_max_left _ _)
      ((le_max_left _ _).trans (Nat.le_succ _)) h16 p hF (fun x ↦ ω (x.cast D.size_eq_N0.symm))
      ⟨fun x ↦ hω.pos _, fun x x' ↦ by
        rw [← dinf_cast D.size_eq_N0.symm]
        exact hω.le_exp_mul _ _⟩
      (dStarD (aC D.toSeqDom) RelativeAverage.oneC F) ((a0 D.toSeqDom)⁻¹ ^ 2 * (√N * M))
      (fun μ x ↦ norm_dStarD_oneC_valForm_formCast_le D.size_eq_N0 ha₀ (hω.pos _).le A (hM _ _))
      _ hYF.symm
    exact bounds_of_valForm_formCast D.size_eq_N0 ha₀ (fun x ↦ (hω.pos x).le) Y h₀ h₁ h₂

/-- **The fluctuation field of a field at the trivial configuration** (Core
`prop:divergence-operators` (iv), `eq:divergence-fluctuation`, `def:fluctuation-propagator`). For
every field `A` with values in `𝔤` there is a field `Y` with `Q_pY = 0` such that `A - Y` is
critical under the constraint on `Q_p`, and such that `Y`, its differences and the Hölder quotients
of its differences at distances up to `L^p` are bounded by `∂^*∂A`, in the units of the level `p`
and in every weight `ω` which changes by a factor at most `e^{rt}` over the distance `tL^p`. The
constants do not depend on the lattice, on the level or on the weight. The lattice `T^{(p)}` has at
least `n₀` points per side. -/
theorem exists_fluctuationField_of_le_cellNum (hG : G.LieInput) (L : ℕ) {β : ℝ} (hβ : 0 < β)
    (hβ₁ : β < 1) :
    ∃ C > 0, ∃ r > 0, ∃ n₀ : ℕ, ∀ S : Scales, S.L = L → ∀ (p : ℕ) (hp : p ≤ S.mT + S.k),
      n₀ ≤ S.cellNum p → ∀ A : Fin 4 × Site S.size → LieSpace hG,
      ∃ Y : Fin 4 × Site S.size → LieSpace hG,
        IsFluctuationField S p hp β C r A Y := by
  obtain ⟨C, hC, r, hr, m₀, H⟩ := exists_fluctuationField_of_le_mT hG L hβ hβ₁
  refine ⟨C, hC, r, hr, 2 * L ^ (max m₀ 1), fun S hS p hp hn A ↦ ?_⟩
  subst hS
  have hm : max m₀ 1 ≤ S.mT + S.k - p :=
    (Nat.pow_le_pow_iff_right S.one_lt_L).1 (Nat.le_of_mul_le_mul_left hn two_pos)
  let S' : Scales := ⟨S.L, S.odd_L, S.three_le_L, p, S.mT + S.k - p, (le_max_right _ _).trans hm⟩
  have hS : S.IsDilation S' := ⟨rfl, Nat.sub_add_cancel hp⟩
  have hs : S.size = S'.size := hS.size_eq
  have hv (A : Fin 4 × Site S.size → LieSpace hG) :=
    hS.levelAverage_formCast (LieSpace hG) hp (hp.trans_eq hS.mT_add_k.symm) A
  obtain ⟨Y, h₁, h₂, h₃⟩ := H S' rfl ((le_max_left _ _).trans hm) p le_rfl (formCast _ hs A)
  obtain ⟨Y, rfl⟩ := (formCast (LieSpace hG) hs).surjective Y
  refine ⟨Y, ?_, fun δ hδ ↦ ?_, fun ω hω M hM ↦ ?_⟩
  · exact (LinearEquiv.map_eq_zero_iff _).1 ((hv Y).symm.trans h₁)
  · have := h₂ (formCast _ hs δ) ((hv δ).trans (by rw [hδ, map_zero]))
    rwa [← map_sub, curvaturePairing_formCast] at this
  · clear H h₁ h₂ hv
    generalize S'.size = n at hs h₃ Y
    subst hs
    exact h₃ ω hω M hM

/-- **The fluctuation field of a field at the trivial configuration**, for the tori with `m_𝕋 ≥ m₀`
and all levels `p ≤ k`: `exists_fluctuationField_of_le_cellNum`, since `T^{(p)}` has at least
`2L^{m_𝕋}` points per side. -/
theorem exists_fluctuationField (hG : G.LieInput) (L : ℕ) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ C > 0, ∃ r > 0, ∃ m₀ : ℕ, ∀ S : Scales, S.L = L → m₀ ≤ S.mT → ∀ (p : ℕ) (hp : p ≤ S.k),
      ∀ A : Fin 4 × Site S.size → LieSpace hG, ∃ Y : Fin 4 × Site S.size → LieSpace hG,
        IsFluctuationField S p (hp.trans (Nat.le_add_left _ _)) β C r A Y := by
  obtain ⟨C, hC, r, hr, n₀, H⟩ := exists_fluctuationField_of_le_cellNum hG L hβ hβ₁
  refine ⟨C, hC, r, hr, n₀, fun S hS hm p hp ↦ H S hS p (hp.trans (Nat.le_add_left _ _)) ?_⟩
  refine hm.trans ((Nat.lt_pow_self S.one_lt_L).le.trans ?_)
  rw [Scales.cellNum]
  exact (Nat.pow_le_pow_right S.L_pos (by omega)).trans (Nat.le_mul_of_pos_left _ two_pos)

end CoreLean.WilsonLoop
