module

public import CoreLean.WilsonLoop.Core.ArtefactVariation
public import CoreLean.WilsonLoop.Core.AverageCurvature
public import CoreLean.WilsonLoop.Core.BlockDistances
public import CoreLean.WilsonLoop.Core.L1Dist
public import CoreLean.WilsonLoop.Core.MinimiserNearPoint
public import CoreLean.WilsonLoop.Core.SmoothGaugeCurvature

/-!
# The blocking artefact at the minimiser of the finer lattice

The parts `K_X = F(M(X)) - 𝓛₂ᵀF(X)` and `q_X = -𝒫ᵀF(X)` of the first variation of the blocking
artefact (`Core/ArtefactVariation.lean`) are small in the units of the layers, if `X` is a regular
configuration of run B: `a_j²‖K_X(p')‖ ≤ C (a₀/a_j)^β` and `a_j³‖q_X(c)‖ ≤ C a₀/a_j`, where `j` is
the layer of `p'` and of `c` (Supplement, `Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`,
`lem:artefact-minimiser`).  The first bound is the Hölder continuity of the first differences near
a point: `F(M(X))` and `𝓛₂ᵀF(X)` are means of the transported values of `F(X)` near `p'`, up to the
second order in the plaquettes.  The second is the quadratic bound of `q_X`.

## Main definitions

* `CoreLean.WilsonLoop.IsArtefactBounded`: the conclusion of `lem:artefact-minimiser` for a field of
  run B.

## Main statements

* `CoreLean.WilsonLoop.exists_norm_artefactCurv_le`: the bound of `K_X` by the plaquettes and the
  oscillation of the transported curvature, on one pair of lattices.
* `CoreLean.WilsonLoop.norm_artefactSource_le_of_plaqBoundHS`: the bound of `q_X` by the plaquettes
  near the bond.
* `CoreLean.WilsonLoop.exists_artefact_bounds_of_mem_regularFields`: `eq:artefact-minimiser` for
  every configuration of `𝔘(α)` of run B.
* `CoreLean.WilsonLoop.exists_artefact_bounds_of_isMinimal`: **`lem:artefact-minimiser`**.

## Implementation notes

* The source reduces the gauge transforms `X = (U^B)^w` to `w = 1` by the covariance of `K_X` and
  `q_X`.  Here the bounds hold for every configuration of `𝔘(α)`, which is invariant under gauge
  transformations, so this step is not needed.
* The constants are those of `Core/MinimiserNearPoint.lean`: `ε₁` appears as `R₂M₁B₃ε₁`, under the
  condition `R₂M₁B₃ε₁ ≤ c`, for the source's `L²B₃ε₁ ≤ c_𝓛` and `2¹⁴√N R₂M₁B₃ε₁ ≤ 1`.
* **Whole torus only.**  The statements are for minimisers on the whole torus, as the source's
  lemma.  The version on a support `W` (Supplement, `cor:core-minimisers-support`) needs a run B
  whose first domain is `Ω'` and not the torus, which `DomainSeq.IsShift` does not cover; it is to
  be planned before `prop:core-minimisers`.

## References

* Supplement, `lem:artefact-minimiser`, `eq:artefact-minimiser`, `lem:average-curvature`,
  `lem:average-lift`, `lem:minimiser-near-point`; Core, `lem:current-plaquettes`.
-/

@[expose] public section

open Finset Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open AverageHolo BlockHolonomies BlockPaths Blocks LatticeKappa LatticePaths RegularAverages

namespace WilsonLoop

/-! ### The two parts on one pair of lattices -/

section Local

variable [NeZero n] {L : ℕ} [NeZero (L * n)] {X : Config N (L * n)} {y : Site n}

omit [NeZero n] in
/-- **The mean curvature is a mean** (Supplement, the proof of `lem:artefact-minimiser`): its
distance from a matrix `Z` is at most that of the transported values of `F(X)` at the plaquettes of
the box `Δ(p')`. -/
theorem norm_meanCurv_sub_le (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) (a : ℂ) (hG : G.LieInput)
    {μ ν : Fin 4} (hμν : μ ≠ ν) {Z : Mat} {ω : ℝ}
    (h : ∀ z, (∀ σ, AxialReference.rep (scaleSite L y) (L / 2) z σ ≤ 3 * (L / 2 : ℕ) + 1) →
      ‖Ad (uG X (scaleSite L y) (L / 2) z) (curv (a / L) hG X μ ν z) - Z‖ ≤ ω) :
    ‖meanCurv a hG L X μ ν y - Z‖ ≤ ω :=
  norm_inv_sq_smul_meanTransport_sub_le hL.pos fun x i hi j hj ↦ h _ fun σ ↦
    rep_le_of_mem_boxR hL hn (plaqIn_translate hμν (offP_inM _ x) (i := i) (j := j)
      (by have := Nat.two_mul_div_two_add_one_of_odd hL; omega)
      (by have := Nat.two_mul_div_two_add_one_of_odd hL; omega)).1 σ

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ}

/-- **The bound of `K_X`** (Supplement, the proof of `lem:artefact-minimiser`, "The bound of
`K_X`"), on one pair of lattices: if the plaquettes of `X` near the centre of the block of `y` are
at most `α`, and the values of `F(X)` there, transported along the axial paths, lie within `ω` of
one matrix, then `‖K_X(p_{μν}(y))‖ ≤ C L⁴ a⁻² α² + 2ω`, with a constant `C` which depends on `G` and
the radius of the average only. -/
theorem exists_norm_artefactCurv_le (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} [NeZero n] {L : ℕ} [NeZero (L * n)], Odd L → 2 * L + 2 ≤ L * n →
      ∀ {a : ℝ}, 0 < a → ∀ (X : GField G (L * n)) (y : Site n) (μ ν : Fin 4) {α ω : ℝ}, 0 ≤ α →
      PlaqBoundHS X.toConfig {z | dinf z (scaleSite L y) ≤ 5 * L} α → 0 ≤ ω →
      ∀ {Z : Mat}, (∀ z,
        (∀ σ, AxialReference.rep (scaleSite L y) (L / 2) z σ ≤ 3 * (L / 2 : ℕ) + 1) →
        ‖Ad (uG X.toConfig (scaleSite L y) (L / 2) z) (curv ((a : ℂ) / L) hG X.toConfig μ ν z) -
          Z‖ ≤ ω) →
      ‖artefactCurv a hG L X.toConfig (blockAverage G hr L X).toConfig μ ν y‖ ≤
        C * (L : ℝ) ^ 4 * α ^ 2 / a ^ 2 + 2 * ω := by
  obtain ⟨C, hC, H⟩ := exists_norm_curv_blockAverage_sub_meanCurv_le hr hG
  refine ⟨C, hC, ?_⟩
  intro n _ L _ hL hn a ha X y μ ν α ω hα hP hω Z hZ
  have : NeZero L := ⟨hL.pos.ne'⟩
  rcases eq_or_ne μ ν with rfl | hμν
  · have e : artefactCurv a hG L X.toConfig (blockAverage G hr L X).toConfig μ μ y = 0 := by
      simp only [artefactCurv, Pi.sub_apply, axialLift₂Transpose_apply, curv_self]
      simp [CoreLean.Ad]
    rw [e, norm_zero]
    positivity
  have hLpos := hL.pos
  have hball {z} (hz : z ∈ boxR (scaleSite L y) (loD (L / 2)) (hiD (L / 2) μ ν)) :
      dinf z (scaleSite L y) ≤ 5 * L := (dinf_le_of_mem_boxR hL hn hz).trans (by omega)
  have h₁ := H hL hn X a y μ ν hα fun μ' ν' z hz ↦
    hP μ' ν' z ⟨hball hz.1, hball hz.2.1, hball hz.2.2.1, hball hz.2.2.2⟩
  rw [Complex.norm_real, Real.norm_of_nonneg ha.le, ← le_div_iff₀' (by positivity)] at h₁
  have h₂ := norm_meanCurv_sub_le (X := X.toConfig) (y := y) hL hn a hG hμν hZ
  have h2n : 2 ≤ n := (Nat.lt_of_mul_lt_mul_left (a := L) (by omega) : 2 < n).le
  have h₃ := norm_axialLift₂Transpose_sub_le (X := X.toConfig)
    (F := curv ((a : ℂ) / L) hG X.toConfig) hL h2n hμν (y := y) (Z := Z) (ω := ω)
    fun x hx _ ↦ hZ x fun σ ↦ by
      have := (bm_blockSite hL h2n x σ).2
      rw [hx] at this
      omega
  rw [artefactCurv, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply]
  set P := curv (a : ℂ) hG (blockAverage G hr L X).toConfig μ ν y
  set Q := meanCurv (a : ℂ) hG L X.toConfig μ ν y
  set T := axialLift₂Transpose L X.toConfig (curv ((a : ℂ) / L) hG X.toConfig) μ ν y
  have e : P - T = (P - Q) + (Q - Z) - (T - Z) := by abel
  rw [e]
  linarith [norm_sub_le ((P - Q) + (Q - Z)) (T - Z), norm_add_le (P - Q) (Q - Z)]

/-- **The bound of `q_X` by the plaquettes near a bond** (Supplement, the proof of
`lem:artefact-minimiser`, "The bound of `q_X`"): `‖q_X(c)‖ ≤ 6 · 2¹⁶ N² L⁵ a⁻³ α²`, if the
plaquettes of `X` near `c` are at most `α`, `L² α ≤ c_𝓛`. -/
theorem norm_artefactSource_le_of_plaqBoundHS (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hL : Odd L) (hn : 2 * L + 2 ≤ L * n) {a : ℝ} (ha : 0 < a) (X : GField G (L * n)) {α : ℝ}
    (hα : 0 ≤ α) (hs : (L : ℝ) ^ 2 * α ≤ averageLiftConst N r) (ρ : Fin 4) (y : Site n)
    (hP : PlaqBoundHS X.toConfig {z | dinf z (scaleSite L y) ≤ 5 * L} α) :
    ‖artefactSource ha hG L X.toConfig (blockAverage G hr L X).toConfig ρ y‖ ≤
      6 * 2 ^ 16 * N ^ 2 * (L : ℝ) ^ 5 * α ^ 2 / a ^ 3 := by
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL.pos
  have hh := Nat.two_mul_div_two_add_one_of_odd hL
  have h2n : 2 ≤ n := (Nat.lt_of_mul_lt_mul_left (a := L) (by omega) : 2 < n).le
  have hb : ‖(a : ℂ) / L‖ = a / L := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, Complex.norm_natCast]
  refine (norm_artefactSource_le hr hG hL hn ha X (φ := (a / L)⁻¹ ^ 2 * (Real.sqrt N * α)) hα
    (by positivity) hs (fun μ ν x hx ρ' y' hx' μ' ν' z hz ↦ hP μ' ν' z ?_)
    (fun μ ν x hx ↦ ?_)).trans_eq ?_
  · have hd {w} (hw : blockPair L ρ' y' w) : dinf w (scaleSite L y) ≤ 5 * L := by
      have h₁ := dinf_scaleSite_le_of_blockPair hw
      have h₂ := hx'.dinf_le hL h2n
      have h₃ := hx.dinf_le hL h2n
      have h₄ := dinf_triangle w (scaleSite L y') (scaleSite L y)
      have h₅ := dinf_triangle (scaleSite L y') x (scaleSite L y)
      rw [dinf_comm (scaleSite L y') x] at h₅
      omega
    exact ⟨hd hz.1, hd hz.2.1, hd hz.2.2.1, hd hz.2.2.2⟩
  · have h₁ := norm_curv_le_hs ((a : ℂ) / L) hG X.isGaugeField_toConfig μ ν x
    rw [hb] at h₁
    refine h₁.trans ?_
    have h₂ := hx.dinf_le hL h2n
    have hstep (w : Site (L * n)) (σ) : dinf (w + unit _ σ) (scaleSite L y) ≤
        dinf w (scaleSite L y) + 1 := by
      have := dinf_triangle (w + unit _ σ) w (scaleSite L y)
      have := dinf_add_unit w σ
      omega
    have h₃ := hstep x μ
    have h₄ := hstep x ν
    have h₅ := hstep (x + unit _ μ) ν
    have hp := hP μ ν x ⟨by simp only [Set.mem_ofPred_eq]; omega,
      by simp only [Set.mem_ofPred_eq]; omega, by simp only [Set.mem_ofPred_eq]; omega,
      by simp only [Set.mem_ofPred_eq]; omega⟩
    gcongr
  · have hN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
    field_simp
    linear_combination (N : ℝ) * α ^ 2 * hN

end Local

/-! ### The two parts in the units of the layers -/

section Layers

variable {S S' : Scales}

/-- A frame in the unit `a_n` is a smooth form, with the constant of one Hölder exponent for the
form and its first differences, and the oscillation of another exponent on a set of the diameter
`d`. -/
theorem IsBoxFrame.isSmoothForm {m : ℕ} {β β' t t' : ℝ} {Λ : Finset (Site S.size)}
    {U : Config N S.size} {v : Site S.size → GLN} {A : Form1 N S.size}
    (h : IsBoxFrame S G m β t Λ U v A) (h' : IsBoxFrame S G m β' t' Λ U v A) (hβ : 0 ≤ β)
    (ht : 0 ≤ t) {d : ℕ} (hd : ∀ x ∈ Λ, ∀ z ∈ Λ, d1 x z ≤ d) :
    IsSmoothForm G (S.spacing 0) (S.spacing m) Λ (U.gauge v) A t'
      (2 * t * ((d : ℝ) / S.L ^ m) ^ β) where
  form_mem := h.form_mem
  eq_expU := h.gauge_eq
  norm_le := h'.norm_le
  norm_gradU_le _ hx := h'.norm_gradU_le hx
  norm_gradU_sub_le x z hx hz := by
    refine (h.norm_gradU_sub_le hβ hx hz).trans ?_
    have := hd x (mem_bondsIn.1 (hx 0).1).1 z (mem_bondsIn.1 (hz 0).1).1
    gcongr

/-- **The plaquettes of a regular configuration near a site of the layer `i + 1`** are at most
`α (a₀/a_i)²` (Supplement, the proof of `lem:artefact-minimiser`, "The plaquettes"). -/
theorem plaqBoundHS_of_mem_regularFields {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
    {hG : G.LieInput} {α : ℝ} (hα : 0 ≤ α) {X : GField G S.size}
    (hX : SupportField.restrict univ X ∈ regularFields D univ hG α) {i ρ : ℕ} {x : Site S.size}
    (hx : x ∈ D.Ω (i + 1)) (hi : i < S.k) (hρ : ρ ≤ R * S.L ^ e * S.L ^ i) :
    PlaqBoundHS X.toConfig {z | dinf z x ≤ ρ} (α * (S.spacing 0 / S.spacing i) ^ 2) := by
  intro μ ν z hz
  have hsub := D.siteBox_subset_Ω_pred hx hi hρ
  refine plaqDev_le_of_forall_mem_plaquettesIn (D := univ ∩ D.Ω i) (V := X) (by positivity)
    (((restrict_mem_regularFields_iff X).1 hX).1 i hi.le) (plaqCorners_subset_iff.2 ?_)
  simp only [univ_inter]
  exact ⟨hsub (mem_siteBox.2 hz.1), hsub (mem_siteBox.2 hz.2.1), hsub (mem_siteBox.2 hz.2.2.1),
    hsub (mem_siteBox.2 hz.2.2.2)⟩

variable [NeZero N]

/-- **The transported curvature near a block, read on a lattice of an equal size** (Supplement, the
proof of `lem:artefact-minimiser`): `IsSmoothForm.norm_Ad_uG_curv_sub_le` at the centre of the block
of `y`, for a field `X` on a lattice of a size `m = L n`. -/
theorem IsSmoothForm.exists_norm_Ad_uG_curv_cast_sub_le [NeZero n] {L m : ℕ} [NeZero m]
    [NeZero (L * n)] (e : m = L * n) (hL : Odd L) (hG : G.LieInput) {X : GField G m} {b s t w : ℝ}
    {Λ : Finset (Site m)} {u : Site m → GLN} {A : Form1 N m} (hu : ∀ x ∈ Λ, u x ∈ G.carrier)
    (H : IsSmoothForm G b s Λ (X.toConfig.gauge u) A t w) (hb : 0 < b) (hbs : L * b ≤ s)
    (ht : t ≤ 1 / 48) {y : Site n}
    (hΛ : ∀ x, dinf x ((scaleSite L y).cast e.symm) ≤ 3 * (L / 2) + 1 → IsInnerSite Λ x)
    (μ ν : Fin 4) :
    ∃ Z : Mat, ∀ z,
      (∀ σ, AxialReference.rep (scaleSite L y) (L / 2) z σ ≤ 3 * (L / 2 : ℕ) + 1) →
      s ^ 2 * ‖Ad (uG (X.cast e).toConfig (scaleSite L y) (L / 2) z)
          (curv (b : ℂ) hG (X.cast e).toConfig μ ν z) - Z‖ ≤
        2 * w + 2 ^ 10 * Real.sqrt N * t ^ 2 * (L * b / s) := by
  subst e
  have hh := Nat.two_mul_div_two_add_one_of_odd hL
  refine ⟨Ad (u (scaleSite L y))⁻¹ (curv (b : ℂ) hG (X.toConfig.gauge u) μ ν (scaleSite L y)),
    fun z hz ↦ ?_⟩
  have h := H.norm_Ad_uG_curv_sub_le hG X.isGField_toConfig hu hb (h := L / 2) (by rwa [hh]) ht hΛ
    hz μ ν
  rwa [hh] at h

omit [NeZero N] in
/-- **The plaquettes of a regular configuration of run B near the block of a site** `y` of the layer
`j` are at most `α (a₀/a_j)²` (Supplement, the proof of `lem:artefact-minimiser`). -/
theorem plaqBoundHS_cast_of_mem_regularFields {h : S.IsShift S'} {e : ℕ} {he : e ≤ S.mT}
    {he' : e ≤ S'.mT} {R : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S' e he' R}
    (hD : D.IsShift h D') {hG : G.LieInput} {α : ℝ} (hα : 0 ≤ α) {X : GField G S'.size}
    (hX : SupportField.restrict univ X ∈ regularFields D' univ hG α) (hR : 5 * S.L ≤ R * S.L ^ e)
    (y : Site S.size) :
    PlaqBoundHS (X.cast h.size_eq).toConfig {z | dinf z (scaleSite S.L y) ≤ 5 * S.L}
      (α * (S.spacing 0 / S.spacing (D.toDomSeq.sc y)) ^ 2) := by
  have hy := (mem_sdiff.1 (D'.mem_sdiff_sc ((scaleSite S.L y).cast h.size_eq.symm))).1
  rw [hD.sc_cast_scaleSite] at hy
  have hk : D.toDomSeq.sc y < S'.k := by
    rw [h.k_eq]
    exact Nat.lt_succ_of_le (D.toDomSeq.sc_le y)
  have := plaqBoundHS_of_mem_regularFields hα hX hy hk (ρ := 5 * S.L) (by
    rw [h.L_eq]
    exact hR.trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _)))
  rw [h.spacing_zero_div] at this
  rw [plaqBoundHS_cast_iff]
  convert this using 1
  ext z
  rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← dinf_cast h.size_eq z,
    Site.cast_symm_cast]

/-- `a₀/a_j ≤ (a₀/a_j)^β` for `β ≤ 1`. -/
theorem Scales.spacing_zero_div_le_rpow (S : Scales) (j : ℕ) {β : ℝ} (hβ₁ : β ≤ 1) :
    S.spacing 0 / S.spacing j ≤ (S.spacing 0 / S.spacing j) ^ β := by
  simpa using Real.rpow_le_rpow_of_exponent_ge
    (div_pos (S.spacing_pos 0) (S.spacing_pos j)) (S.spacing_zero_div_le_one j) hβ₁

/-- A distance `24 L` on the fine lattice of run B in the unit `L^{j+1}`, to the power `β`, is at
most `24 (a₀/a_j)^β`. -/
theorem Scales.rpow_mul_div_pow_succ_le (S : Scales) (j : ℕ) {β : ℝ} (hβ₁ : β ≤ 1) :
    (((24 * S.L : ℕ) : ℝ) / S.L ^ (j + 1)) ^ β ≤ 24 * (S.spacing 0 / S.spacing j) ^ β := by
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hs := S.spacing_pos j
  have ha := S.spacing_pos 0
  have e : ((24 * S.L : ℕ) : ℝ) / S.L ^ (j + 1) = 24 * (S.spacing 0 / S.spacing j) := by
    rw [S.spacing_eq_pow_mul j, pow_succ]
    push_cast
    field_simp
  rw [e, Real.mul_rpow (by norm_num) (by positivity)]
  gcongr
  simpa using Real.rpow_le_rpow_of_exponent_le (x := 24) (by norm_num) hβ₁

/-- **The oscillation of the transported curvature near a block of run B** (Supplement, the proof of
`lem:artefact-minimiser`), from a frame of run B on the sites within `3L` of the centre of the
block, in the unit `a_j` of run A. -/
theorem IsBoxFrame.exists_norm_Ad_uG_curv_cast_sub_le (h : S.IsShift S') (hG : G.LieInput) {j : ℕ}
    {β β' t t' : ℝ} {X : GField G S'.size} {y : Site S.size} {v : Site S'.size → GLN}
    {A : Form1 N S'.size}
    (H : IsBoxFrame S' G (j + 1) β t (siteBox ((scaleSite S.L y).cast h.size_eq.symm) (3 * S.L))
      X.toConfig v A)
    (H' : IsBoxFrame S' G (j + 1) β' t' (siteBox ((scaleSite S.L y).cast h.size_eq.symm) (3 * S.L))
      X.toConfig v A)
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (ht : 0 ≤ t) (ht' : t' ≤ 1 / 48) (μ ν : Fin 4) :
    ∃ Z : Mat, ∀ z,
      (∀ σ, AxialReference.rep (scaleSite S.L y) (S.L / 2) z σ ≤ 3 * (S.L / 2 : ℕ) + 1) →
      S.spacing j ^ 2 * ‖Ad (uG (X.cast h.size_eq).toConfig (scaleSite S.L y) (S.L / 2) z)
          (curv ((S.spacing 0 : ℂ) / S.L) hG (X.cast h.size_eq).toConfig μ ν z) - Z‖ ≤
        (96 * t + 2 ^ 10 * Real.sqrt N * t' ^ 2) * (S.spacing 0 / S.spacing j) ^ β := by
  have hL₃ := S.three_le_L
  have hL₀ : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hs := S.spacing_pos j
  have ha := S.spacing_pos 0
  set y' : Site S'.size := (scaleSite S.L y).cast h.size_eq.symm with hy'
  have hsm := H.isSmoothForm H' hβ ht (d := 24 * S.L) fun x hx z hz ↦ by
    have h₁ := d1_le_four_dinf x z
    have h₂ := dinf_triangle x y' z
    have h₃ := mem_siteBox.1 hx
    have h₄ := mem_siteBox.1 hz
    rw [dinf_comm z y'] at h₄
    omega
  have eb : (S.L : ℝ) * S'.spacing 0 = S.spacing 0 := by
    rw [h.spacing_zero]
    field_simp
  rw [h.spacing_succ] at hsm
  obtain ⟨Z, hZ⟩ := hsm.exists_norm_Ad_uG_curv_cast_sub_le h.size_eq S.odd_L hG H.gauge_mem
    (S'.spacing_pos 0) (eb.trans_le (S.spacing_monotone (Nat.zero_le j))) ht' (y := y) (fun x hx ↦
      isInnerSite_of_forall_dinf_le (x := y') (r := 3 * (S.L / 2) + 1)
        (fun z hz ↦ mem_siteBox.2 (by rw [dinf_comm]; omega)) (by rwa [dinf_comm])) μ ν
  refine ⟨Z, fun z hz ↦ ?_⟩
  have h₁ := hZ z hz
  rw [eb, h.spacing_zero, Complex.ofReal_div, Complex.ofReal_natCast, h.L_eq] at h₁
  refine h₁.trans ?_
  have hσβ := S.spacing_zero_div_le_rpow j hβ₁
  have h₂ := S.rpow_mul_div_pow_succ_le j hβ₁
  have h₃ := mul_le_mul_of_nonneg_left h₂ ht
  have h₄ := mul_le_mul_of_nonneg_left hσβ
    (by positivity : 0 ≤ 2 ^ 10 * Real.sqrt N * t' ^ 2)
  linarith

/-- The bound of `lem:artefact-minimiser` for `K_X` in the unit `s`, from the bound on one pair of
lattices with the plaquettes `α (a/s)²` and the oscillation `κ τ (a/s)^β / s²`. -/
private theorem sq_mul_curv_bound_le {a s α τ κ c β : ℝ} (ha : 0 < a) (hs : 0 < s)
    (has : a / s ≤ (a / s) ^ β) (h₁ : a / s ≤ 1) (hα : 0 ≤ α) (hατ : α ≤ τ) (hτ : τ ≤ 1)
    (hc : 0 ≤ c) :
    s ^ 2 * (c * (α * (a / s) ^ 2) ^ 2 / a ^ 2 + 2 * (κ * τ * (a / s) ^ β / s ^ 2)) ≤
      (c + 2 * κ) * τ * (a / s) ^ β := by
  have hσ₀ : 0 < a / s := by positivity
  have e : s ^ 2 * (c * (α * (a / s) ^ 2) ^ 2 / a ^ 2 + 2 * (κ * τ * (a / s) ^ β / s ^ 2)) =
      c * (α ^ 2 * (a / s) ^ 2) + 2 * κ * τ * (a / s) ^ β := by
    field_simp
  have h₂ : α ^ 2 ≤ τ := (pow_le_of_le_one hα (hατ.trans hτ) two_ne_zero).trans hατ
  have h₃ : (a / s) ^ 2 ≤ (a / s) ^ β := (pow_le_of_le_one hσ₀.le h₁ two_ne_zero).trans has
  have h₄ : α ^ 2 * (a / s) ^ 2 ≤ τ * (a / s) ^ β :=
    mul_le_mul h₂ h₃ (by positivity) (hα.trans hατ)
  rw [e]
  linarith [mul_le_mul_of_nonneg_left h₄ hc]

variable [CompactSpace G.carrier] {r : ℝ}

/-- **The blocking artefact is small in the units of the layers** (Supplement, the conclusion of
`lem:artefact-minimiser`): for a field `X` of run B with plaquettes of the size `α`, the hypothesis
of `lem:average-lift`(ii) and the bounds `eq:artefact-minimiser` of `K_X` and `q_X`, with the
constants `t β` of the first one for the exponents `0 < β < 1`.  A bound at the site `y` of the
layer `j` of run A concerns the plaquettes with the first corner `y` and the bonds from `y`. -/
structure IsArtefactBounded (hr : G.IsLogRadius r) (hG : G.LieInput) (h : S.IsShift S') {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (X : GField G S'.size) (α : ℝ)
    (t : ℝ → ℝ) : Prop where
  /-- `L² α ≤ c_𝓛`. -/
  sq_mul_le : (S.L : ℝ) ^ 2 * α ≤ averageLiftConst N r
  /-- The plaquettes on the blocks of every bond are at most `α`. -/
  plaqBound : ∀ μ y, PlaqBoundHS (X.cast h.size_eq).toConfig {z | blockPair S.L μ y z} α
  /-- `a_j²‖K_X(p')‖ ≤ t(β) (a₀/a_j)^β`. -/
  norm_curv_le : ∀ (y : Site S.size) (β : ℝ), 0 < β → β < 1 → ∀ μ ν : Fin 4,
    S.spacing (D.toDomSeq.sc y) ^ 2 * ‖artefactCurv (S.spacing 0 : ℂ) hG S.L
        (X.cast h.size_eq).toConfig (h.average hr X).toConfig μ ν y‖ ≤
      t β * (S.spacing 0 / S.spacing (D.toDomSeq.sc y)) ^ β
  /-- `a_j³‖q_X(c)‖ ≤ 6 · 2¹⁶ N² L⁵ α² a₀/a_j`. -/
  norm_source_le : ∀ (y : Site S.size) (ρ : Fin 4),
    S.spacing (D.toDomSeq.sc y) ^ 3 * ‖artefactSource (S.spacing_pos 0) hG S.L
        (X.cast h.size_eq).toConfig (h.average hr X).toConfig ρ y‖ ≤
      6 * 2 ^ 16 * N ^ 2 * (S.L : ℝ) ^ 5 * α ^ 2 * (S.spacing 0 / S.spacing (D.toDomSeq.sc y))

section Bounds

variable {h : S.IsShift S'} {e : ℕ} {he : e ≤ S.mT} {he' : e ≤ S'.mT} {R : ℕ}
  {D : DomainSeq S e he R} {D' : DomainSeq S' e he' R}

/-- **The bound of `q_X` in the units of the layers** (Supplement, the proof of
`lem:artefact-minimiser`, "The bound of `q_X`"). -/
theorem norm_artefactSource_le_of_mem_regularFields (hr : G.IsLogRadius r) (hG : G.LieInput)
    (hD : D.IsShift h D') {α : ℝ} (hα : 0 ≤ α) (hs : (S.L : ℝ) ^ 2 * α ≤ averageLiftConst N r)
    {X : GField G S'.size} (hX : SupportField.restrict univ X ∈ regularFields D' univ hG α)
    (hR : 5 * S.L ≤ R * S.L ^ e) (y : Site S.size) (ρ : Fin 4) :
    S.spacing (D.toDomSeq.sc y) ^ 3 * ‖artefactSource (S.spacing_pos 0) hG S.L
        (X.cast h.size_eq).toConfig (h.average hr X).toConfig ρ y‖ ≤
      6 * 2 ^ 16 * N ^ 2 * (S.L : ℝ) ^ 5 * α ^ 2 *
        (S.spacing 0 / S.spacing (D.toDomSeq.sc y)) := by
  have ha := S.spacing_pos 0
  have hs₀ := S.spacing_pos (D.toDomSeq.sc y)
  have h₀ : 0 ≤ S.spacing 0 / S.spacing (D.toDomSeq.sc y) := by positivity
  have h₁ := norm_artefactSource_le_of_plaqBoundHS hr hG S.odd_L
    (S.two_mul_L_add_two_le (Nat.zero_le _)) ha (X.cast h.size_eq) (by positivity)
    ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hα
      (pow_le_one₀ h₀ (S.spacing_zero_div_le_one _))) (by positivity)).trans hs) ρ y
    (plaqBoundHS_cast_of_mem_regularFields hD hα hX hR y)
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq ?_
  field_simp

/-- **The bound of `K_X` in the units of the layers, from a frame** (Supplement, the proof of
`lem:artefact-minimiser`, "The bound of `K_X`"): there is `C > 0`, which depends on `G` and the
radius of the average, such that at every site `y` with a frame of `X` at the centre of its block,
with the constants `B(β) τ`, `B(1/2) τ ≤ 1/48` and `α ≤ τ ≤ 1`,
`a_j²‖K_X(p')‖ ≤ (C L⁴ + 192 B(β) + 2¹¹ √N B(1/2)) τ (a₀/a_j)^β`. -/
theorem exists_norm_artefactCurv_le_of_hasFrameNear (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S S' : Scales} {h : S.IsShift S'} {e : ℕ} {he : e ≤ S.mT}
      {he' : e ≤ S'.mT} {R : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S' e he' R},
      D.IsShift h D' → ∀ {M : ℕ}, S.L ≤ M → 5 * S.L ≤ R * S.L ^ e →
      ∀ {α τ : ℝ} {B : ℝ → ℝ}, 0 ≤ α → α ≤ τ → τ ≤ 1 → (∀ β, 0 ≤ B β) → B (1 / 2) * τ ≤ 1 / 48 →
      ∀ {X : GField G S'.size}, SupportField.restrict univ X ∈ regularFields D' univ hG α →
      ∀ {y : Site S.size}, HasFrameNear D' X M (fun β ↦ B β * τ)
        ((scaleSite S.L y).cast h.size_eq.symm) →
      ∀ {β : ℝ}, 0 < β → β < 1 → ∀ μ ν : Fin 4, S.spacing (D.toDomSeq.sc y) ^ 2 *
          ‖artefactCurv (S.spacing 0 : ℂ) hG S.L (X.cast h.size_eq).toConfig
            (h.average hr X).toConfig μ ν y‖ ≤
        (C * S.L ^ 4 + 192 * B β + 2 ^ 11 * Real.sqrt N * B (1 / 2)) * τ *
          (S.spacing 0 / S.spacing (D.toDomSeq.sc y)) ^ β := by
  obtain ⟨C, hC, HK⟩ := exists_norm_artefactCurv_le (G := G) hr hG
  refine ⟨C, hC, ?_⟩
  intro S S' h e he he' R D D' hD M hLM hR α τ B hα hατ hτ hB hBτ X hX y ⟨v, A, hA⟩ β hβ hβ₁ μ ν
  have ha := S.spacing_pos 0
  have hs₀ := S.spacing_pos (D.toDomSeq.sc y)
  have hτ₀ := hα.trans hατ
  have h3 : 3 * S.L ≤ M * S'.L ^ (D.toDomSeq.sc y + 1) := by
    rw [h.L_eq, mul_comm 3]
    exact Nat.mul_le_mul hLM (S.three_le_L.trans (Nat.le_self_pow (Nat.succ_ne_zero _) S.L))
  rw [hD.sc_cast_scaleSite] at hA
  -- the oscillation of the transported curvature
  obtain ⟨Z, hZ⟩ := ((hA β hβ hβ₁).mono (siteBox_mono _ h3)).exists_norm_Ad_uG_curv_cast_sub_le h hG
    ((hA (1 / 2) (by norm_num) (by norm_num)).mono (siteBox_mono _ h3)) hβ.le hβ₁.le
    (mul_nonneg (hB β) hτ₀) hBτ μ ν
  have hκ : 96 * (B β * τ) + 2 ^ 10 * Real.sqrt N * (B (1 / 2) * τ) ^ 2 ≤
      (96 * B β + 2 ^ 10 * Real.sqrt N * B (1 / 2)) * τ := by
    have h₁ : (B (1 / 2) * τ) ^ 2 ≤ B (1 / 2) * τ :=
      pow_le_of_le_one (mul_nonneg (hB _) hτ₀) (by linarith) two_ne_zero
    linarith [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 ^ 10 * Real.sqrt N)]
  have hω : 0 ≤ (96 * B β + 2 ^ 10 * Real.sqrt N * B (1 / 2)) * τ *
      (S.spacing 0 / S.spacing (D.toDomSeq.sc y)) ^ β / S.spacing (D.toDomSeq.sc y) ^ 2 := by
    have := hB β
    have := hB (1 / 2)
    positivity
  have h₁ := HK S.odd_L (S.two_mul_L_add_two_le (Nat.zero_le _)) ha (X.cast h.size_eq) y μ ν
    (by positivity) (plaqBoundHS_cast_of_mem_regularFields hD hα hX hR y) hω fun z hz ↦ by
      rw [le_div_iff₀' (by positivity)]
      exact (hZ z hz).trans (mul_le_mul_of_nonneg_right hκ (by positivity))
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans
    ((sq_mul_curv_bound_le ha hs₀ (S.spacing_zero_div_le_rpow _ hβ₁.le)
      (S.spacing_zero_div_le_one _) hα hατ hτ (by positivity)).trans_eq ?_)
  ring

omit [NeZero N] [CompactSpace G.carrier] in
/-- The plaquettes on the blocks of every bond of a regular configuration of run B. -/
theorem plaqBoundHS_blockPair_of_mem_regularFields {hG : G.LieInput} (hD : D.IsShift h D') {α : ℝ}
    (hα : 0 ≤ α) {X : GField G S'.size}
    (hX : SupportField.restrict univ X ∈ regularFields D' univ hG α)
    (hR : 5 * S.L ≤ R * S.L ^ e) (μ : Fin 4) (y : Site S.size) :
    PlaqBoundHS (X.cast h.size_eq).toConfig {z | blockPair S.L μ y z} α := by
  have hL := S.L_pos
  refine (plaqBoundHS_cast_of_mem_regularFields hD hα hX hR y).mono (fun w hw ↦ ?_)
    (mul_le_of_le_one_right hα (pow_le_one₀ ?_ (S.spacing_zero_div_le_one _)))
  · exact (dinf_scaleSite_le_of_blockPair hw).trans (by omega)
  · exact (div_pos (S.spacing_pos _) (S.spacing_pos _)).le

end Bounds

variable [ConnectedSpace G.carrier]

/-- **The blocking artefact at a regular configuration of run B** (Supplement,
`lem:artefact-minimiser`, for every configuration of `𝔘(α)`; see the implementation notes).  There
are `m₀` and `c > 0`, which depend on `G`, `L` and the radius of the average, and `C(β) ≥ 0`, which
depends on these and `β`, with the following property.  Let `D`, `D'` be the sequences of the two
runs, with a block size `L^e ≥ L M`, `M ≥ L^{m₀}`, a separation of at least `27` and
`10 L^e < L^{m_𝕋}`.  Then the artefact is bounded (`IsArtefactBounded`) for every `X ∈ 𝔘(α)` of
run B with `M α ≤ c`, with the constants `C(β) M α`. -/
theorem exists_artefact_bounds_of_mem_regularFields (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 5 ≤ L) :
    ∃ (m₀ : ℕ) (c : ℝ) (C : ℝ → ℝ), 0 < c ∧ (∀ β, 0 ≤ C β) ∧
      ∀ {S S' : Scales}, S.L = L → ∀ (h : S.IsShift S') {e : ℕ} {he : e ≤ S.mT} {he' : e ≤ S'.mT}
        {R : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S' e he' R}, D.IsShift h D' →
      ∀ {M : ℕ}, L ^ m₀ ≤ M → L * M ≤ L ^ e → 27 ≤ R → 10 * L ^ e < L ^ S.mT →
      ∀ {α : ℝ}, 0 ≤ α → M * α ≤ c → ∀ {X : GField G S'.size},
        SupportField.restrict univ X ∈ regularFields D' univ hG α →
        IsArtefactBounded hr hG h D X α fun β ↦ C β * (M * α) := by
  obtain ⟨m₀, c, B, hc, hB, Hnear⟩ := exists_boxFrame_near_of_mem_regularFields (G := G) hG hL
  obtain ⟨C, hC, HK⟩ := exists_norm_artefactCurv_le_of_hasFrameNear (G := G) hr hG
  have hLr : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hcL := averageLiftConst_pos (N := N) hr.pos
  have hB₂ := hB (1 / 2)
  refine ⟨max m₀ 1, min (min c 1) (min (1 / (48 * (B (1 / 2) + 1))) (averageLiftConst N r / L ^ 2)),
    fun β ↦ C * L ^ 4 + 192 * B β + 2 ^ 11 * Real.sqrt N * B (1 / 2), by positivity,
    fun β ↦ by have := hB β; positivity, ?_⟩
  intro S S' hSL h e he he' R D D' hD M hM hMe hR hmT α hα hαc X hX
  subst hSL
  obtain ⟨⟨hc₁, hc₂⟩, hc₃, hc₄⟩ := by simpa only [le_min_iff] using hαc
  have hM' : S.L ^ m₀ ≤ M := (Nat.pow_le_pow_right S.L_pos (le_max_left _ _)).trans hM
  have hLM : S.L ≤ M := (Nat.le_self_pow (by omega) S.L).trans hM
  have hαM : α ≤ M * α := le_mul_of_one_le_left hα (by exact_mod_cast (by omega : 1 ≤ M))
  have hs : (S.L : ℝ) ^ 2 * α ≤ averageLiftConst N r := by
    rw [le_div_iff₀' (by positivity)] at hc₄
    exact (mul_le_mul_of_nonneg_left hαM (by positivity)).trans hc₄
  have hBα : B (1 / 2) * (M * α) ≤ 1 / 48 := by
    rw [le_div_iff₀ (by positivity)] at hc₃
    linarith [hα.trans hαM]
  have hR₅ : 5 * S.L ≤ R * S.L ^ e :=
    Nat.mul_le_mul (by omega) ((Nat.le_mul_of_pos_right _ (by omega)).trans hMe)
  refine ⟨hs, plaqBoundHS_blockPair_of_mem_regularFields hD hα hX hR₅, fun y β hβ hβ₁ ↦ ?_,
    norm_artefactSource_le_of_mem_regularFields hr hG hD hα hs hX hR₅⟩
  have hA := Hnear h.L_eq D' hM' hMe hR (h.mT_eq ▸ hmT) (subset_univ _) hα hc₁ hX
    ((scaleSite S.L y).cast h.size_eq.symm) (subset_univ _)
  rw [SupportField.extend_restrict_univ] at hA
  exact HK hD hLM hR₅ hα hαM hc₂ hB hBα hX hA hβ hβ₁

/-- **The blocking artefact at the minimisers of run B** (Supplement, `lem:artefact-minimiser`; see
the implementation notes for the constants).  There are `m₀` and `c > 0`, which depend on `G`, `L`
and the radius of the average, and `C(β) ≥ 0`, which depends on these and `β`, such that under (H1)
and (H2), with `m₀ ≤ eM₁` for `M₁ = L^{eM₁}` and `R₂M₁B₃ε₁ ≤ c`, the artefact is bounded
(`IsArtefactBounded`) for every gauge transform `X = (U^B)^w` of a minimal configuration of run B,
with the plaquettes `B₃ε₁` and the constants `C(β) R₂M₁B₃ε₁`. -/
theorem exists_artefact_bounds_of_isMinimal (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    (hL : 5 ≤ L) :
    ∃ (m₀ : ℕ) (c : ℝ) (C : ℝ → ℝ), 0 < c ∧ (∀ β, 0 ≤ C β) ∧
      ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG → m₀ ≤ K.eM₁ →
      ∀ {S S' : Scales} {h : S.IsShift S'} {e : ℕ} {he : e ≤ S.mT} {he' : e ≤ S'.mT}
        {R : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S' e he' R}, D.IsShift h D' →
      ∀ {V : Data G S} {ε₁ : ℝ}, K.EqualData hr D V ε₁ → (K.R₂ * K.M₁ : ℕ) * (K.B₃ * ε₁) ≤ c →
      ∀ (X₀ : GField G (S'.cellNum 0)) {U : SupportField G univ},
        IsMinimal hr D' univ hG K.a₀v (V.shift h X₀) U →
      ∀ (w : Site S'.size → G.carrier) {X : GField G S'.size}, X = (U.extend 1).gauge w →
        IsArtefactBounded hr hG h D X (K.B₃ * ε₁)
          fun β ↦ C β * ((K.R₂ * K.M₁ : ℕ) * (K.B₃ * ε₁)) := by
  obtain ⟨m₀, c, C, hc, hC, H⟩ := exists_artefact_bounds_of_mem_regularFields (G := G) hr hG hL
  refine ⟨m₀, c, C, hc, hC, ?_⟩
  intro K hK hm S S' h e he he' R D D' hD V ε₁ E hεc X₀ U hU w X hX
  have := E.neZero_R
  have hM : L ^ m₀ ≤ K.R₂ * K.M₁ :=
    (Nat.pow_le_pow_right K.L_pos hm).trans (Nat.le_mul_of_pos_left _ K.R₂_pos)
  have hreg := gauge_mem_regularFields ((E.minimalOrbit_shift hK h).mem_regularFields_of_isMinimal
    E.nonneg E.le_a₁v ((hD.isRegularData_shift_univ_iff hr X₀ V).2 E.isRegularData) hU) w
  have e : SupportField.restrict univ X = U.gauge w := by
    rw [hX, ← SupportField.restrict_extend (GField.gauge 1 w) (U.gauge w),
      SupportField.extend_gauge]
  exact H E.L_eq h hD hM E.L_mul_le E.le_R E.ten_mul_lt (mul_nonneg K.B₃_pos.le E.nonneg) hεc
    (by rwa [e])

end Layers

end WilsonLoop

end CoreLean
