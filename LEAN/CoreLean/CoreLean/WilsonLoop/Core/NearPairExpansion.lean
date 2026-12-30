module

public import CoreLean.WilsonLoop.Core.CurrentDerivative
public import CoreLean.WilsonLoop.Core.NearPairChart

/-!
# The expansion of a term about an affine field

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-smooth`, "The third order" and "The quadratic part": let `B = ∂l + L + R` be a field and `J` a second entry. A term at the pair `(e^{iaB}, J)` is its value at the trivial pair and half its second derivative at `(L, 0)`, up to an error of the third order in the size of `(B, J)` and an error of the second order which contains the size of `(R, J)`.

* `IsNearSize`: the size of a field and a second entry at a scale.
* `RegularFamily.IsRegular.norm_term_sub_secondForm_le`: the expansion.
* `RegularFamily.IsRegular.iteratedDeriv_ofCurrent_eq_secondForm`: the second derivative at `(L, 0)` is that of the term along the pairs of `e^{iasL}` with their currents, if `∂^*∂L = 0`.
-/

@[expose] public section

open Finset Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Blocks _root_.CoreLean.GaugeGroup

/-- The restriction to the real axis of a function of a complex variable has the same derivative. -/
private theorem hasDerivAt_ofReal {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {g : ℂ → F} {g' : F} (h : HasDerivAt g g' 0) : HasDerivAt (fun t : ℝ ↦ g t) g' 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h2 := HasDerivAt.scomp_of_eq (0 : ℝ) h h1 Complex.ofReal_zero.symm
  rwa [one_smul] at h2

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {X : Finset (Site S.size)} {j : ℕ} {β ρ ρ' : ℝ} {P P' : Form1 N S.size × Form1 N S.size}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A field and a second entry of the size `ρ` at the scale `j` on `X`** (Core, the proof of `lem:cell-smooth`, "The third order"): the seven numbers of the quadruple of forms are at most `ρ`. -/
structure IsNearSize (G : GaugeGroup N) (S : Scales) (X : Finset (Site S.size)) (j : ℕ) (β ρ : ℝ) (P : Form1 N S.size × Form1 N S.size) : Prop where
  fst_mem : ∀ μ x, P.1 μ x ∈ G.lieC
  snd_mem : ∀ μ x, P.2 μ x ∈ G.lieC
  field : IsFieldOfSize S 1 X j ρ P.1
  entry : HasDivergenceSize G S 1 X j β ρ fun b ↦ P.2 b.1.1 b.1.2

namespace IsNearSize

theorem mono (h : IsNearSize G S X j β ρ P) (hρ : ρ ≤ ρ') : IsNearSize G S X j β ρ' P := ⟨h.1, h.2, h.3.mono_const hρ, h.4.mono_const hρ⟩

theorem add (hG : G.LieInput) (h : IsNearSize G S X j β ρ P) (h' : IsNearSize G S X j β ρ' P') : IsNearSize G S X j β (ρ + ρ') (P + P') :=
  ⟨fun μ x ↦ (G.lieCSubmodule hG).add_mem (h.1 μ x) (h'.1 μ x), fun μ x ↦ (G.lieCSubmodule hG).add_mem (h.2 μ x) (h'.2 μ x), h.3.add h'.3, h.4.add hG h'.4⟩

theorem smul (hG : G.LieInput) (z : ℂ) (h : IsNearSize G S X j β ρ P) : IsNearSize G S X j β (‖z‖ * ρ) (z • P) := by
  have hscale {a : ℝ} {M : Mat} (h : a * ‖M‖ ≤ ρ) : a * ‖z • M‖ ≤ ‖z‖ * ρ := by
    rw [norm_smul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  refine ⟨fun μ x ↦ (G.lieCSubmodule hG).smul_mem z (h.1 μ x), fun μ x ↦ (G.lieCSubmodule hG).smul_mem z (h.2 μ x), ⟨fun b hb ↦ hscale (h.3.A_le b hb), fun x μ ν hx ↦ ?_⟩, ?_⟩
  · rw [Prod.smul_fst, Pi.smul_apply, ← DfwLinearMap_apply, map_smul, Pi.smul_apply]
    exact hscale (h.3.grad_le x μ ν hx)
  · obtain ⟨F, hF, hs⟩ := h.4
    refine ⟨z • F, hF.smul hG z, ⟨fun x hx μ ν hy ↦ hscale (hs.K_le x hx μ ν hy), ?_, fun x hx hy ↦ hscale (hs.ψ_le x hx hy), ?_, fun b hb ht ↦ hscale (hs.p_le b hb ht)⟩⟩
    · rw [mul_div_assoc]
      exact hs.K_holder.smul z
    · rw [mul_div_assoc]
      exact hs.ψ_holder.smul z

end IsNearSize

/-- Every field and second entry with values in `𝔤^c` has a size which is at most a multiple of their norm; the multiple depends on the lattice and the scale. -/
theorem exists_isNearSize_norm (hG : G.LieInput) (S : Scales) (X : Finset (Site S.size)) (j : ℕ) (β : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ v : NearForms S.size hG, IsNearSize G S X j β (C * ‖v‖) (fun μ x ↦ (v (.inl (μ, x)) : Mat), fun μ x ↦ (v (.inr (μ, x)) : Mat)) := by
  have h0 := S.spacing_pos 0
  have hj := S.spacing_pos j
  obtain ⟨C, hC⟩ : ∃ C, C = S.spacing j + S.spacing j ^ 2 * ((S.spacing 0)⁻¹ * 2) + S.spacing j ^ 3 := ⟨_, rfl⟩
  have h1 : 0 ≤ S.spacing j ^ 2 * ((S.spacing 0)⁻¹ * 2) := by positivity
  have h3 : 0 ≤ S.spacing j ^ 3 := by positivity
  have hC0 : 0 < C := by linarith only [hC, hj, h1, h3]
  have hv : ∀ (v : NearForms S.size hG) i, ‖(v i : Mat)‖ ≤ ‖v‖ := fun v i ↦ norm_le_pi_norm v i
  refine ⟨C, hC0, fun v ↦ ⟨fun μ x ↦ (v _).2, fun μ x ↦ (v _).2, ⟨fun b _ ↦ ?_, fun x μ ν _ ↦ ?_⟩, ⟨SecondEntryForms.ofP fun μ x ↦ (v (.inr (μ, x)) : Mat), SecondEntryForms.isFormOf_ofP (fun b _ ↦ (v _).2) (fun _ _ ↦ rfl), SecondEntryForms.isOfSizeOn_ofP (by positivity) fun b _ _ ↦ ?_⟩⟩⟩
  · exact mul_le_mul (by linarith only [hC, h1, h3]) (hv v _) (norm_nonneg _) hC0.le
  · have h2 : ‖Dfw (S.spacing 0 : ℂ) 1 μ (fun x ↦ (v (.inl (ν, x)) : Mat)) x‖ ≤ (S.spacing 0)⁻¹ * 2 * ‖v‖ := by
      rw [Dfw, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h4 := norm_sub_le (v (.inl (ν, x + unit _ μ)) : Mat) (v (.inl (ν, x)) : Mat)
      have h5 : Ad ((1 : Config N S.size) μ x) (v (.inl (ν, x + unit _ μ)) : Mat) = v (.inl (ν, x + unit _ μ)) := Ad_one _
      rw [h5]
      linarith only [h4, hv v (.inl (ν, x + unit _ μ)), hv v (.inl (ν, x))]
    calc _ ≤ S.spacing j ^ 2 * ((S.spacing 0)⁻¹ * 2 * ‖v‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = S.spacing j ^ 2 * ((S.spacing 0)⁻¹ * 2) * ‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hC, hj, h3]) (norm_nonneg _)
  · exact mul_le_mul (by linarith only [hC, hj, h1]) (hv v _) (norm_nonneg _) hC0.le

namespace RegularFamily.IsRegular

variable {π c : CubeGrid S.size} {E : RegularFamily N π c} {D : PairSets N π} {E₀ κ ρ₀ : ℝ} (hE : E.IsRegular G D E₀ κ) {hG : G.LieInput} {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num) {z : c.Idx} (hz : z ∈ c.pointsIn (π.unionSites X)) (hρ₀ : 0 < ρ₀)
  (hmem : ∀ {P : Form1 N S.size × Form1 N S.size}, IsNearSize G S (π.unionSites X) j β ρ₀ P → nearPair (S.spacing 0 : ℂ) (π.unionSites X) P.1 P.2 ∈ D X)

include hρ₀ hmem

omit hρ₀ in
theorem nearChart_mem {s : ℂ} (h : IsNearSize G S (π.unionSites X) j β ρ P) (hs : ‖s‖ * ρ ≤ ρ₀) : nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) (s • toNearForms hG P) ∈ D X := by
  have h1 := (h.smul hG s).mono hs
  rw [← map_smul, nearChart_toNearForms hG _ (fun b _ ↦ h1.1 b.1 b.2) (fun b _ ↦ h1.2 b.1 b.2)]
  exact hmem h1

/-- The pairs near the trivial one lie in the domain of the term. -/
theorem eventually_nearChart_mem : ∀ᶠ v in 𝓝 (0 : NearForms S.size hG), nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) v ∈ D X := by
  obtain ⟨C, hC, h⟩ := exists_isNearSize_norm hG S (π.unionSites X) j β
  have h1 : Tendsto (fun v : NearForms S.size hG ↦ C * ‖v‖) (𝓝 0) (𝓝 0) := (continuous_const.mul continuous_norm).tendsto' 0 0 (by simp)
  filter_upwards [h1.eventually (Iio_mem_nhds hρ₀)] with v hv
  exact hmem ((h v).mono (le_of_lt hv))

include hE hX hz

/-- The second derivative at a field and a second entry of the size `ρ` is at most `8 E₀ e^{-κd(X)} (ρ/ρ₀)²`. -/
theorem norm_secondForm_le_of_isNearSize (hρ : 0 < ρ) (h : IsNearSize G S (π.unionSites X) j β ρ P) :
    ‖fderiv ℂ (fderiv ℂ (fun v : NearForms S.size hG ↦ E X (nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) v) z)) 0 (toNearForms hG P) (toNearForms hG P)‖ ≤ 8 * (E₀ * Real.exp (-κ * π.linSize X)) * (ρ / ρ₀) ^ 2 := by
  have h1 := hE.norm_secondForm_nearChart_le hX hz (eventually_nearChart_mem hρ₀ hmem) (v := toNearForms hG P) (div_pos hρ₀ hρ) fun s hs ↦ nearChart_mem hmem h (by
    rw [mem_ball_zero_iff, lt_div_iff₀ hρ] at hs
    exact hs.le)
  rw [iteratedFDeriv_two_apply] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  refine h1.trans_eq ?_
  field_simp

/-- The second derivative at two directions of the sizes `ρ` and `ρ'` is at most `16 E₀ e^{-κd(X)} ρρ'/ρ₀²`. -/
theorem norm_secondForm_le_of_isNearSize_of_isNearSize (hρ : 0 < ρ) (hρ' : 0 < ρ') (h : IsNearSize G S (π.unionSites X) j β ρ P) (h' : IsNearSize G S (π.unionSites X) j β ρ' P') :
    ‖fderiv ℂ (fderiv ℂ (fun v : NearForms S.size hG ↦ E X (nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) v) z)) 0 (toNearForms hG P) (toNearForms hG P')‖ ≤ 16 * (E₀ * Real.exp (-κ * π.linSize X)) * (ρ * ρ' / ρ₀ ^ 2) := by
  have han := hE.analyticAt_nearChart_term hX hz (eventually_nearChart_mem (hG := hG) hρ₀ hmem)
  obtain ⟨T, hT⟩ : ∃ T, T = fderiv ℂ (fderiv ℂ (fun v : NearForms S.size hG ↦ E X (nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) v) z)) 0 := ⟨_, rfl⟩
  have hsym : ∀ u v, T u v = T v u := by
    rw [hT]
    exact (han.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
  have hn : ∀ {t : ℝ}, 0 < t → ‖(t : ℂ)‖ = t := fun ht ↦ by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have hV := ((h.smul hG (ρ' : ℂ)).add hG (h'.smul hG (ρ : ℂ))).mono (ρ' := 2 * (ρ * ρ')) (by rw [hn hρ, hn hρ']; linarith only)
  have hW := ((h.smul hG (ρ' : ℂ)).add hG (h'.smul hG (-(ρ : ℂ)))).mono (ρ' := 2 * (ρ * ρ')) (by rw [norm_neg, hn hρ, hn hρ']; linarith only)
  have h1 := hE.norm_secondForm_le_of_isNearSize (hG := hG) hX hz hρ₀ hmem (by positivity) hV
  have h2 := hE.norm_secondForm_le_of_isNearSize (hG := hG) hX hz hρ₀ hmem (by positivity) hW
  rw [← hT] at h1 h2 ⊢
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at h1 h2
  have e : 4 * ((ρ : ℂ) * ρ') * T (toNearForms hG P) (toNearForms hG P') =
      ((ρ' : ℂ) * ((ρ' : ℂ) * T (toNearForms hG P) (toNearForms hG P) + (ρ : ℂ) * T (toNearForms hG P') (toNearForms hG P)) + (ρ : ℂ) * ((ρ' : ℂ) * T (toNearForms hG P) (toNearForms hG P') + (ρ : ℂ) * T (toNearForms hG P') (toNearForms hG P'))) -
      ((ρ' : ℂ) * ((ρ' : ℂ) * T (toNearForms hG P) (toNearForms hG P) + -(ρ : ℂ) * T (toNearForms hG P') (toNearForms hG P)) + -(ρ : ℂ) * ((ρ' : ℂ) * T (toNearForms hG P) (toNearForms hG P') + -(ρ : ℂ) * T (toNearForms hG P') (toNearForms hG P'))) := by
    rw [hsym (toNearForms hG P') (toNearForms hG P)]
    ring
  have h4 := (congrArg norm e).trans_le ((norm_sub_le _ _).trans (add_le_add h1 h2))
  rw [norm_mul, norm_mul, norm_mul, hn hρ, hn hρ', Complex.norm_ofNat] at h4
  refine le_of_mul_le_mul_left (a := 4 * (ρ * ρ')) (h4.trans_eq ?_) (by positivity)
  field_simp
  ring

/-- **The third order**: a term at a field and a second entry of the size `ρ ≤ ρ₀/2` is its value at the trivial pair and half its second derivative, up to `2 E₀ e^{-κd(X)} (ρ/ρ₀)³`. -/
theorem norm_term_sub_half_secondForm_le (hsimple : G.IsSimple) (hρ : 0 < ρ) (h2 : 2 * ρ ≤ ρ₀) (h : IsNearSize G S (π.unionSites X) j β ρ P) :
    ‖E X (nearPair (S.spacing 0 : ℂ) (π.unionSites X) P.1 P.2) z - E X .trivial z - 2⁻¹ * fderiv ℂ (fderiv ℂ (fun v : NearForms S.size hG ↦ E X (nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) v) z)) 0 (toNearForms hG P) (toNearForms hG P)‖ ≤ 2 * (E₀ * Real.exp (-κ * π.linSize X)) * (ρ / ρ₀) ^ 3 := by
  have hD := eventually_nearChart_mem (hG := hG) hρ₀ hmem
  have han := hE.analyticAt_nearChart_term hX hz hD
  obtain ⟨v, hv⟩ : ∃ v, v = toNearForms hG P := ⟨_, rfl⟩
  have hr : ∀ s ∈ ball (0 : ℂ) (ρ₀ / ρ), nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) (s • v) ∈ D X := fun s hs ↦ by
    rw [mem_ball_zero_iff, lt_div_iff₀ hρ] at hs
    rw [hv]
    exact nearChart_mem hmem h hs.le
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun s ↦ E X (nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) (s • v)) z := ⟨_, rfl⟩
  have hga : AnalyticOnNhd ℂ g (ball 0 (ρ₀ / ρ)) := by
    rw [hg]
    exact (hE.differentiableOn_nearChart_term hX hz (φ := fun s : ℂ ↦ s • v) (differentiableOn_id.smul_const v) hr).analyticOnNhd isOpen_ball
  have hb : ∀ s ∈ ball (0 : ℂ) (ρ₀ / ρ), ‖g s‖ ≤ E₀ * Real.exp (-κ * π.linSize X) := fun s hs ↦ by
    rw [hg]
    exact hE.norm_le X hX z hz _ (hr s hs)
  have hr2 : 2 ≤ ρ₀ / ρ := by rwa [le_div_iff₀ hρ]
  have h3 := hga.norm_taylor_remainder_two_le_of_ball (by linarith only [hr2]) hb (v := 1) (by rw [norm_one]; linarith only [hr2])
  have h4 : fderiv ℂ g 0 = 0 := by
    have hl : HasDerivAt (fun s : ℂ ↦ s • v) v 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    have h5 := han.differentiableAt.hasFDerivAt
    rw [hE.fderiv_nearChart_term_eq_zero hX hz hD hsimple] at h5
    have h6 : HasDerivAt g 0 0 := by
      rw [hg]
      exact h5.comp_hasDerivAt_of_eq (0 : ℂ) hl (zero_smul ℂ v).symm
    rw [h6.hasFDerivAt.fderiv]
    ext
    simp
  have h5 : fderiv ℂ (fderiv ℂ g) 0 1 1 = fderiv ℂ (fderiv ℂ (fun v : NearForms S.size hG ↦ E X (nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) v) z)) 0 v v := by
    have h6 := iteratedDeriv_two_complexLine han v
    rw [← hg, iteratedDeriv_eq_iteratedFDeriv, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at h6
    exact h6
  have h6 : g 1 = E X (nearPair (S.spacing 0 : ℂ) (π.unionSites X) P.1 P.2) z := by
    rw [hg]
    simp only [one_smul]
    rw [hv, nearChart_toNearForms hG _ (fun b _ ↦ h.1 b.1 b.2) (fun b _ ↦ h.2 b.1 b.2)]
  have h7 : g 0 = E X .trivial z := by
    rw [hg]
    simp only [zero_smul]
    rw [nearChart_zero]
  rw [zero_add, h4, _root_.zero_apply, sub_zero, h5, h6, h7, norm_one, one_div_div, smul_eq_mul, hv] at h3
  exact h3

/-- **The expansion of a term about an affine field** (Core, the proof of `lem:cell-smooth`, "The quadratic part"): let `B = ∂l + L + R`, let `(B, J)`, `(L, 0)`, `(R, J)` be of the sizes `τ ≤ ρ₀/2`, `σ`, `δ`. Then the term at `(e^{iaB}, J)` is its value at the trivial pair and half its second derivative at `(L, 0)`, up to an error of the third order in `τ` and one of the second order which contains `δ`. -/
theorem norm_term_sub_secondForm_le [CompactSpace G.carrier] (hsimple : G.IsSimple) {τ σ δ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hδ : 0 < δ) (h2 : 2 * τ ≤ ρ₀) {l : Form0 N S.size} (hl : ∀ x, l x ∈ G.lieC) {L R J : Form1 N S.size}
    (hB : IsNearSize G S (π.unionSites X) j β τ (flatGradient (S.spacing 0 : ℂ) l + L + R, J)) (hL : IsNearSize G S (π.unionSites X) j β σ (L, 0)) (hR : IsNearSize G S (π.unionSites X) j β δ (R, J)) :
    ‖E X (nearPair (S.spacing 0 : ℂ) (π.unionSites X) (flatGradient (S.spacing 0 : ℂ) l + L + R) J) z - E X .trivial z - 2⁻¹ * fderiv ℂ (fderiv ℂ (fun v : NearForms S.size hG ↦ E X (nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) v) z)) 0 (toNearForms hG (L, 0)) (toNearForms hG (L, 0))‖ ≤
      E₀ * Real.exp (-κ * π.linSize X) * (2 * (τ / ρ₀) ^ 3 + 16 * (σ * δ / ρ₀ ^ 2) + 4 * (δ / ρ₀) ^ 2) := by
  have hD := eventually_nearChart_mem (hG := hG) hρ₀ hmem
  have han := hE.analyticAt_nearChart_term hX hz hD
  have h1 := hE.norm_term_sub_half_secondForm_le (hG := hG) hX hz hρ₀ hmem hsimple hτ h2 hB
  have h3 := hE.norm_secondForm_le_of_isNearSize_of_isNearSize (hG := hG) hX hz hρ₀ hmem hσ hδ hL hR
  have h4 := hE.norm_secondForm_le_of_isNearSize (hG := hG) hX hz hρ₀ hmem hδ hR
  have hgr : ∀ μ x, flatGradient (S.spacing 0 : ℂ) l μ x ∈ G.lieC := fun μ x ↦ (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem (hl _) (hl _))
  have h0 : ∀ μ x, (0 : Form1 N S.size) μ x ∈ G.lieC := fun _ _ ↦ (G.lieCSubmodule hG).zero_mem
  have w := fun {A J : Form1 N S.size} (hA : ∀ μ x, A μ x ∈ G.lieC) (hJ : ∀ μ x, J μ x ∈ G.lieC) ↦ hE.secondForm_nearChart_gradient hX hz (S.spacing_pos 0).ne' hD hsimple hA hJ hl
  have w1 := w hgr h0
  have w2 := w hL.1 h0
  have w3 := w hR.1 hR.2
  obtain ⟨T, hT⟩ : ∃ T, T = fderiv ℂ (fderiv ℂ (fun v : NearForms S.size hG ↦ E X (nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) v) z)) 0 := ⟨_, rfl⟩
  have hsym : ∀ u v, T u v = T v u := by
    rw [hT]
    exact (han.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp)
  rw [← hT] at h1 h3 h4 w1 w2 w3 ⊢
  have e : ((flatGradient (S.spacing 0 : ℂ) l + L + R, J) : Form1 N S.size × Form1 N S.size) = (flatGradient (S.spacing 0 : ℂ) l, 0) + (L, 0) + (R, J) := by simp
  have e2 : T (toNearForms hG (flatGradient (S.spacing 0 : ℂ) l + L + R, J)) (toNearForms hG (flatGradient (S.spacing 0 : ℂ) l + L + R, J)) = T (toNearForms hG (L, 0)) (toNearForms hG (L, 0)) + 2 * T (toNearForms hG (L, 0)) (toNearForms hG (R, J)) + T (toNearForms hG (R, J)) (toNearForms hG (R, J)) := by
    rw [e]
    simp only [map_add, _root_.add_apply]
    rw [hsym (toNearForms hG (L, 0)) (toNearForms hG (flatGradient (S.spacing 0 : ℂ) l, 0)), hsym (toNearForms hG (R, J)) (toNearForms hG (flatGradient (S.spacing 0 : ℂ) l, 0)), hsym (toNearForms hG (R, J)) (toNearForms hG (L, 0)), w1, w2, w3]
    ring
  rw [e2] at h1
  dsimp only at h1
  obtain ⟨u, hu⟩ : ∃ u, u = E X (nearPair (S.spacing 0 : ℂ) (π.unionSites X) (flatGradient (S.spacing 0 : ℂ) l + L + R) J) z - E X .trivial z := ⟨_, rfl⟩
  rw [← hu] at h1 ⊢
  calc _ = ‖(u - 2⁻¹ * (T (toNearForms hG (L, 0)) (toNearForms hG (L, 0)) + 2 * T (toNearForms hG (L, 0)) (toNearForms hG (R, J)) + T (toNearForms hG (R, J)) (toNearForms hG (R, J)))) + T (toNearForms hG (L, 0)) (toNearForms hG (R, J)) + 2⁻¹ * T (toNearForms hG (R, J)) (toNearForms hG (R, J))‖ := by
        congr 1
        ring
    _ ≤ 2 * (E₀ * Real.exp (-κ * π.linSize X)) * (τ / ρ₀) ^ 3 + 16 * (E₀ * Real.exp (-κ * π.linSize X)) * (σ * δ / ρ₀ ^ 2) + 2⁻¹ * (8 * (E₀ * Real.exp (-κ * π.linSize X)) * (δ / ρ₀) ^ 2) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h3)) ?_)
        rw [norm_mul, norm_inv, Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left h4 (by norm_num)
    _ = _ := by ring

omit hρ₀ hmem in
/-- **The term along the pairs of an affine field with their currents** (Core, the proof of `lem:cell-smooth`, "The quadratic part"): if `∂^*∂L = 0` on the bonds of `X`, then the tangent of the current of `e^{iasL}` at `s = 0` vanishes there, so that the second derivative of the term along `s ↦ (e^{iasL}, J(e^{iasL}))` is that of the chart at `(L, 0)`. -/
theorem iteratedDeriv_ofCurrent_eq_secondForm [NeZero N] (hsimple : G.IsSimple) (hD : ∀ᶠ v in 𝓝 (0 : NearForms S.size hG), nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) v ∈ D X) (ha : (S.spacing 0 : ℂ) ≠ 0) {L : Form1 N S.size} (hL : ∀ μ x, L μ x ∈ G.lieC) (hL0 : ∀ b ∈ bondsIn (π.unionSites X), hessLin (S.spacing 0 : ℂ) hG ha 1 L b.1 b.2 = 0) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ E X (PairOn.ofCurrent (S.spacing 0 : ℂ) hG (π.unionSites X) (expMul (S.spacing 0 : ℂ) ((s : ℂ) • L) 1)) z) 0 ∧
      iteratedDeriv 2 (fun s : ℝ ↦ E X (PairOn.ofCurrent (S.spacing 0 : ℂ) hG (π.unionSites X) (expMul (S.spacing 0 : ℂ) ((s : ℂ) • L) 1)) z) 0 =
        fderiv ℂ (fderiv ℂ (fun v : NearForms S.size hG ↦ E X (nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) v) z)) 0 (toNearForms hG (L, 0)) (toNearForms hG (L, 0)) := by
  classical
  have han := hE.analyticAt_nearChart_term hX hz hD
  obtain ⟨W, hW⟩ : ∃ W : ℂ → Config N S.size, W = fun s ↦ expMul (S.spacing 0 : ℂ) (s • L) 1 := ⟨_, rfl⟩
  have hW0 : W 0 = 1 := by
    funext μ x
    refine Units.ext ?_
    simp [hW, expMul]
  have hWa : ∀ s μ x, AnalyticAt ℂ (fun s ↦ (W s μ x : Mat)) s := fun s μ x ↦ by
    rw [hW]
    exact expMul_family_analyticAt _ (fun _ ↦ 1) (fun s : ℂ ↦ s • L) (fun _ _ ↦ analyticAt_const) (fun μ x ↦ analyticAt_id.smul analyticAt_const) μ x
  have hWd : ∀ μ x, HasDerivAt (fun s ↦ (W s μ x : Mat)) (((Complex.I * S.spacing 0) • L) μ x) 0 := fun μ x ↦ by
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℂ) ((Complex.I * (S.spacing 0 : ℂ)) • L μ x) (0 : ℂ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h1
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_))
    rw [hW]
    simp only [expMul, Pi.smul_apply, Pi.one_apply, mul_one, expU_val]
    rw [smul_comm]
  have hWC : ∀ s μ x, W s μ x ∈ G.complexified := fun s ↦ by
    rw [hW]
    exact expMul_mem_complexified hG (fun _ _ ↦ G.complexified.one_mem) fun μ x ↦ (G.lieCSubmodule hG).smul_mem s (hL μ x)
  -- the current on the bonds of `X`
  obtain ⟨K, hK⟩ : ∃ K : ℂ → Form1 N S.size, K = fun s μ x ↦ if (μ, x) ∈ bondsIn (π.unionSites X) then current (S.spacing 0 : ℂ) hG (W s) μ x else 0 := ⟨_, rfl⟩
  have hKm : ∀ s μ x, K s μ x ∈ G.lieC := fun s μ x ↦ by
    rw [hK]
    dsimp only
    split_ifs with h
    · exact (PairOn.memComplexified_ofCurrent _ _ (hWC s) ⟨(μ, x), h⟩).2
    · exact (G.lieCSubmodule hG).zero_mem
  have hKa : ∀ s, AnalyticAt ℂ K s := fun s ↦ by
    have h1 := analyticAt_current (S.spacing 0 : ℂ) hG (hWa s)
    refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ ?_
    rw [hK]
    by_cases h : (μ, x) ∈ bondsIn (π.unionSites X)
    · simp only [h, if_true]
      exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h1 μ) x
    · simp only [h, if_false]
      exact analyticAt_const
  have hKr : HasDerivAt (fun t : ℝ ↦ K t) 0 0 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ current (S.spacing 0 : ℂ) hG (W t)) (currentDerivOne (S.spacing 0 : ℂ) hG ((Complex.I * S.spacing 0) • L)) 0 :=
      hasDerivAt_current_of_eq_one (c := fun t : ℝ ↦ W t) (S.spacing 0 : ℂ) hG (fun μ x ↦ hasDerivAt_ofReal (hWd μ x)) (by rw [Complex.ofReal_zero, hW0])
    rw [currentDerivOne_I_mul_smul_of_mem (S.spacing 0 : ℂ) hG ha hL] at h0
    refine hasDerivAt_pi.2 fun μ ↦ hasDerivAt_pi.2 fun x ↦ ?_
    rw [hK]
    by_cases h : (μ, x) ∈ bondsIn (π.unionSites X)
    · simp only [h, if_true]
      have h2 := hasDerivAt_pi.1 (hasDerivAt_pi.1 h0 μ) x
      rwa [hL0 _ h] at h2
    · simp only [h, if_false]
      exact hasDerivAt_const _ _
  have hKd : HasDerivAt K 0 0 := by
    have h1 := (hKa 0).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ ↦ K t) (deriv K 0) 0 := hasDerivAt_ofReal h1
    rwa [h2.unique hKr] at h1
  obtain ⟨Z, hZ⟩ : ∃ Z : ℂ → NearForms S.size hG, Z = fun s ↦ toNearForms hG (s • L, K s) := ⟨_, rfl⟩
  have hK0 : K 0 = 0 := by
    funext μ x
    rw [hK]
    simp [hW0]
  have hZ0 : Z 0 = 0 := by
    rw [hZ]
    simp only [zero_smul, hK0]
    exact map_zero _
  have hZa : ∀ s, AnalyticAt ℂ Z s := fun s ↦ by
    rw [hZ]
    exact ((toNearForms hG).analyticAt _).comp ((analyticAt_id.smul analyticAt_const).prod (hKa s))
  have hZd : HasDerivAt Z (toNearForms hG (L, 0)) 0 := by
    rw [hZ]
    have h1 : HasDerivAt (fun s : ℂ ↦ s • L) L 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const L
    exact (toNearForms hG).hasFDerivAt.comp_hasDerivAt (0 : ℂ) (h1.prodMk hKd)
  have hZc : ∀ s, nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) (Z s) = PairOn.ofCurrent (S.spacing 0 : ℂ) hG (π.unionSites X) (W s) := fun s ↦ by
    rw [hZ]
    dsimp only
    rw [nearChart_toNearForms (P := (s • L, K s)) hG _ (fun b _ ↦ (G.lieCSubmodule hG).smul_mem s (hL b.1 b.2)) (fun b _ ↦ hKm s b.1 b.2)]
    unfold nearPair PairOn.ofCurrent PairOn.ofConfig
    congr 1 <;> funext b
    · rw [hW]
      simp [expMul]
    · rw [hK]
      exact ite_eq_left b.2
  obtain ⟨f, hf⟩ : ∃ f, f = fun v : NearForms S.size hG ↦ E X (nearChart hG (S.spacing 0 : ℂ) (π.unionSites X) v) z := ⟨_, rfl⟩
  have hfa : AnalyticAt ℂ f 0 := hf ▸ han
  have e : (fun s : ℝ ↦ E X (PairOn.ofCurrent (S.spacing 0 : ℂ) hG (π.unionSites X) (expMul (S.spacing 0 : ℂ) ((s : ℂ) • L) 1)) z) = fun s : ℝ ↦ (f ∘ Z) ((s : ℂ) • (1 : ℂ)) := funext fun s ↦ by
    rw [hf, smul_eq_mul, mul_one, Function.comp_apply, hZc, hW]
  have hg : AnalyticAt ℂ (f ∘ Z) 0 := hfa.comp_of_eq (hZa 0) hZ0
  obtain ⟨h1, h2⟩ := iteratedDeriv_two_line hg (1 : ℂ)
  rw [e, ← hf]
  refine ⟨h1, h2.trans ?_⟩
  have hfe : ∀ᶠ y in 𝓝 (Z 0), AnalyticAt ℂ f y := by rw [hZ0]; exact hfa.eventually_analyticAt
  rw [iteratedFDeriv_two_comp_analytic hfe (Eventually.of_forall hZa), hZ0, hf, hE.fderiv_nearChart_term_eq_zero hX hz hD hsimple, ← hf, iteratedFDeriv_two_apply, hZd.hasFDerivAt.fderiv]
  simp

end RegularFamily.IsRegular

end CoreLean.WilsonLoop

end
