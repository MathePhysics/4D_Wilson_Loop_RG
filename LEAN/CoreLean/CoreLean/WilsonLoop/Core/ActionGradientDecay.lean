module

public import CoreLean.WilsonLoop.Core.BoxActionCritical
public import CoreLean.WilsonLoop.Core.BoxOldAction

/-!
# The first order of the action at a base, with the decay of `lem:two-minimisers`

Let `U₀` be a critical configuration on a support of a sequence of domains, for the data `V₀`, and
let `K` be the part of the first order of the background field at `(V₀, U₀)` in a field `B` on the
bonds of the layers, which vanishes off a set `S₂` of bonds.  The configurations of
`thm:background-field`(iii) for the data `e^{itB}V₀` are critical, and `lem:two-minimisers`(ii)
compares their plaquettes with those of `U₀`:
`| |U(t)(∂p) - 1| - |U₀(∂p) - 1| | ≤ 10 C_c |t| ‖B‖ e^{-½ δ₂ d(p)} (a₀/a_j)²`, `d(p)` the weighted
distance of `p` to `S₂`.  The term of the action is `½|U(∂p) - 1|²`, so its derivative at `t = 0`
is at most `10 C_c ‖B‖ e^{-½ δ₂ d(p)} (a₀/a_j)² |U₀(∂p) - 1|`.  This is the bound of the weight at
`U^♮_0` in the proof of `prop:wilson-terms` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, step (5b)).

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.TwoMinimisersComparison.norm_fderiv_plaquetteActionOn_le`:
  the bound for an action with a weight, plaquette by plaquette.
* `CoreLean.WilsonLoop.MinimiserConstants.TwoMinimisersComparison`
  `.norm_fderiv_plaquetteActionOn_le_card`: its sum, for plaquettes of `U₀` of the size
  `β (a₀/a_j)²`.

## Implementation notes

* The Core bounds the term of a plaquette by `thm:background-field`(iv), the decay of the
  derivatives of the background field.  Here the decay is that of `lem:two-minimisers`(ii), a
  consequence of the same theorem; the rate is `½ δ₂`.

## References

* Core, `prop:wilson-terms` (step (5b), "The weight at `U^♮_0`"), `lem:two-minimisers`(ii),
  `thm:background-field`(iii), `lem:summation`, `eq:operation-class`.
-/

@[expose] public section

open Finset Filter Asymptotics

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup RetainedVariational SequenceIndex

/-- **A derivative from a bound of the first order**: if `|f(t) - f(0)| ≤ A|t| + B t²` for small
`t`, then `|f'(0)| ≤ A`. -/
theorem abs_le_of_hasDerivAt_of_abs_sub_le {f : ℝ → ℝ} {a A B : ℝ} (hf : HasDerivAt f a 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ᶠ t in 𝓝 0, |f t - f 0| ≤ A * |t| + B * t ^ 2) : |a| ≤ A := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  refine hf.le_of_lip' (by positivity) ?_
  have ht : ∀ᶠ t : ℝ in 𝓝 0, B * |t| < δ :=
    ((continuous_const.mul continuous_abs).tendsto' 0 0 (by simp)).eventually (gt_mem_nhds hδ)
  filter_upwards [h, ht] with t h ht
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero]
  nlinarith [abs_nonneg t, sq_abs t]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {hr : G.IsLogRadius r} {hG : G.LieInput}

namespace MinimiserConstants

variable {K : MinimiserConstants G r L} {eMc : ℕ} {Kd : BackgroundFieldNumbers}
  {Q : LocalisedBackgroundConstants} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq S e he R} {heM₁ : K.eM₁ ≤ S.mT + S.k} {Z : D.Support K.eM₁ heM₁ K.R₂}
  {V₀ : Data G S} {U₀ : GField G S.size} {ρ B₆ α α' b : ℝ}
  {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG}
  {S₂ : (j : ℕ) → Set (Fin 4 × Site (S.cellNum j))}

/-- **The first order of the action at a base, plaquette by plaquette** (Core, `prop:wilson-terms`,
step (5b), "The weight at `U^♮_0`").  Let `(V₀, U₀)` be a base of the background field of a sequence
`D` on a support `Z`, with `U₀ ∈ 𝔘_Z(α)`, and let `α' > α` satisfy `eq:operation-class` and
`α' ≤ B₃ a^v_1`.  Let `B` be a field with values in `𝔤` on the bonds of the layers, `B = 0` off
`S₂` and `‖B‖ ≤ b` on `S₂`, and `K` the part of the first order in `B` of the background field.
For a weight `w` of the plaquettes, and numbers `d(p)` which are at most the weighted distance of
the corners of `p` to the ends of the bonds of `S₂`,

`|d/dt A_Z(w, e^{ia₀tK}U₀)|_{t=0}| ≤
  10 C_c b ∑_p |w(p)| e^{-½ δ₂ d(p)} (a₀/a_{j(p)})² |U₀(∂p) - 1|`,
`j(p)` the least index of the layers of the corners of `p`. -/
theorem TwoMinimisersComparison.norm_fderiv_plaquetteActionOn_le [ConnectedSpace G.carrier]
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q) (hD : K.Fits D) (heMc : eMc ≤ e) (hR : 27 ≤ R)
    (h : D.IsComplexAxialMinimiserDefined hG Z.sites K.a₀v V₀ U₀ ρ B₆ (V₀.toLayer D)) (hρ : 0 < ρ)
    (hU₀ : SupportField.restrict Z.sites U₀ ∈ regularFields D Z.sites hG α) (hα : α < α')
    (hα' : K.IsOperationClass Kd eMc α') (hα'₁ : α' ≤ K.B₃ * K.a₁v) (hb : 0 ≤ b)
    (hB₁ : ∀ i (hi : i ≤ S.k), ∀ c ∈ D.layerBonds i hi, c ∉ S₂ i → B i c = 0)
    (hB₂ : ∀ i (hi : i ≤ S.k), ∀ c ∈ D.layerBonds i hi, c ∈ S₂ i → ‖LieSpace.val (B i c)‖ ≤ b)
    (w : Site S.size × Fin 4 × Fin 4 → ℝ) {d : Site S.size × Fin 4 × Fin 4 → ℝ}
    (hd : ∀ p ∈ plaquettesIn Z.sites, w p ≠ 0 → ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2,
      ∀ i (hi : i ≤ S.k), ∀ c ∈ D.layerBonds i hi, c ∈ S₂ i → ∀ y ∈ bondEnds c,
        d p ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) ((S.cells i hi).centre y)) :
    ‖fderiv ℂ (fun A ↦ plaquetteActionOn Z.sites w
        (expMul ((S.spacing 0 : ℝ) : ℂ) A U₀.toConfig)) 0
        (D.supportBackgroundDeriv hG Z.sites V₀ U₀ ρ B₆ (D.lieRows hG B))‖ ≤
      10 * Q.Cc * b * ∑ p ∈ plaquettesIn Z.sites, |w p| * Real.exp (-(Q.δ₂ / 2 * d p)) *
        (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 2 * plaqDev U₀ p := by
  obtain rfl := hD.L_eq
  have hRM := hD.two_mul_L_le
  have hW := Z.hasCollar hD.two_le_R₂_mul
  obtain ⟨F, hF₀, hmin, hO, hact⟩ :=
    h.exists_curve hr hRM K.a₀v_pos.le hD.a₀v_le_regAvgSmallConst hW hρ B
  obtain ⟨a, ha, hder⟩ := hact w
  rw [ha, Complex.norm_real, Real.norm_eq_abs]
  set s : Site S.size × Fin 4 × Fin 4 → ℝ := fun p ↦
    Real.exp (-(Q.δ₂ / 2 * d p)) * (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 2
  have hCc := Q.Cc_nonneg
  -- critical configurations
  have hreg : ∀ᶠ t in 𝓝 0, SupportField.restrict Z.sites (F t) ∈ regularFields D Z.sites hG α' :=
    (SupportField.tendsto_restrict_of_isBigO hO).eventually
      (eventually_mem_regularFields_of_lt (hF₀ ▸ hU₀) hα)
  have hcrit : ∀ᶠ t : ℝ in 𝓝 0, IsCritical hr D Z.sites hG K.a₀v (Data.expMul hG (t • B) V₀)
      (SupportField.restrict Z.sites (F t)) := by
    filter_upwards [hmin, hreg] with t h₁ h₂
    have hB₃ := K.B₃_pos
    exact K.isCritical_of_isMinimal hD Z (ε₁ := K.a₁v) le_rfl h₁.1 (regularFields_mono hα'₁ h₂)
  have hcrit₀ : IsCritical hr D Z.sites hG K.a₀v V₀ (SupportField.restrict Z.sites (F 0)) := by
    simpa using hcrit.self_of_nhds
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, |t| * b ≤ 8 * Q.Cs * K.B₃ * Q.aCirc := by
    have := Q.Cs_pos
    have := K.B₃_pos
    have := Q.aCirc_pos
    exact (((continuous_abs.mul continuous_const).tendsto' 0 0 (by simp)).eventually
      (gt_mem_nhds (show 0 < 8 * Q.Cs * K.B₃ * Q.aCirc by positivity))).mono fun _ h ↦ h.le
  refine (abs_le_of_hasDerivAt_of_abs_sub_le hder
    (A := ∑ p ∈ plaquettesIn Z.sites, |w p| * (10 * Q.Cc * b * s p) * plaqDev U₀ p)
    (B := ∑ p ∈ plaquettesIn Z.sites, |w p| * ((10 * Q.Cc * b * s p) ^ 2 / 2))
    (sum_nonneg fun _ _ ↦ by positivity) (sum_nonneg fun _ _ ↦ by positivity) ?_).trans_eq ?_
  · filter_upwards [hcrit, hreg, hsmall] with t ht hreg_t hts
    have hset : K.IsTwoMinimisersSetting hr hG eMc Kd Z V₀ (Data.expMul hG (t • B) V₀)
        (SupportField.restrict Z.sites (F 0)) (SupportField.restrict Z.sites (F t)) (t • B) S₂ 0
          (|t| * b) :=
      { fits := hD
        eMc_le := heMc
        twentySeven_le := hR
        isCritical_left := hcrit₀
        isCritical_right := ht
        isRegularData := (hcrit₀.isRegularData_of_mem_regularFields hRM hW hα'.nonneg
          hα'.le_regAvgSmallConst hreg.self_of_nhds).mono hα'.le_εStar
        b₁_nonneg := le_rfl
        b₂_nonneg := by positivity
        eqOnLayers := .refl _ _ _
        norm_le_of_notMem := fun i hi c hc hcS ↦ by simp [hB₁ i hi c hc hcS]
        norm_le_of_mem := fun i hi c hc hcS ↦ by
          simpa [norm_smul] using mul_le_mul_of_nonneg_left (hB₂ i hi c hc hcS) (abs_nonneg t) }
    rw [re_plaquetteActionOn_eq_sum, re_plaquetteActionOn_eq_sum, ← sum_sub_distrib, sum_mul,
      sum_mul, ← sum_add_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
    by_cases hw : w p = 0
    · simp [hw]
    have hx := hQ.abs_plaqDev_sub_le hset (by simpa using hts) hα' hreg.self_of_nhds hreg_t hp
      (fun z hz ↦ D.plaqMinLayer_le_sc hz) (hd p hp hw) (F 0) (F t)
    rw [SupportField.extend_restrict, SupportField.extend_restrict] at hx
    have hx₀ : plaqDev (F 0) p = plaqDev U₀ p := by
      rw [← SupportField.extend_restrict (D := Z.sites) (F 0), hF₀,
        SupportField.plaqDev_extend_congr _ U₀ _ hp, SupportField.extend_restrict]
    rw [hx₀, zero_add, abs_sub_comm] at hx
    rw [hx₀]
    have hs : 10 * Q.Cc * (Real.exp (-(Q.δ₂ / 2 * d p)) * (|t| * b)) *
        (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 2 = 10 * Q.Cc * b * s p * |t| := by
      simp only [s]
      ring
    rw [hs] at hx
    have hy := (plaqDev U₀ p).coe_nonneg
    have hy' := (plaqDev (F t) p).coe_nonneg
    set y : ℝ := (plaqDev U₀ p : ℝ)
    set y' : ℝ := (plaqDev (F t) p : ℝ)
    set c := 10 * Q.Cc * b * s p
    calc |w p * (y' ^ 2 / 2) - w p * (y ^ 2 / 2)| = |w p| * (|y' - y| * ((y' + y) / 2)) := by
          rw [show w p * (y' ^ 2 / 2) - w p * (y ^ 2 / 2) = w p * ((y' - y) * ((y' + y) / 2)) by
            ring, abs_mul, abs_mul, abs_of_nonneg (a := (y' + y) / 2) (by linarith)]
      _ ≤ |w p| * (c * |t| * ((y + c * |t| + y) / 2)) := by
          gcongr
          linarith [(abs_le.1 hx).2]
      _ = _ := by
          rw [← sq_abs t]
          ring
  · rw [mul_sum]
    exact sum_congr rfl fun p _ ↦ by simp only [s]; ring

/-- **The first order of the action at a base** (Core, `prop:wilson-terms`, step (5b), "The weight
at `U^♮_0`"), in the setting of `norm_fderiv_plaquetteActionOn_le`.  Let the block size satisfy the
condition `r₁(½, ½ δ₂) ≤ RM` of `lem:summation`, let the ends of the bonds of `S₂` lie in a finite
subset `E` of `𝐁`, and let `|w| ≤ 1`.  If the plaquettes `p` with `w(p) ≠ 0` have
`|U₀(∂p) - 1| ≤ β (a₀/a_{j(p)})²` and the weighted distance at least `D₀` from `E`, then

`|d/dt A_Z(w, e^{ia₀tK}U₀)|_{t=0}| ≤ 240 L⁴ C_c c₁(½, ½ δ₂) #E β b e^{-¼ δ₂ D₀}`. -/
theorem TwoMinimisersComparison.norm_fderiv_plaquetteActionOn_le_card [ConnectedSpace G.carrier]
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q) (hD : K.Fits D) (heMc : eMc ≤ e) (hR : 27 ≤ R)
    (h : D.IsComplexAxialMinimiserDefined hG Z.sites K.a₀v V₀ U₀ ρ B₆ (V₀.toLayer D)) (hρ : 0 < ρ)
    (hU₀ : SupportField.restrict Z.sites U₀ ∈ regularFields D Z.sites hG α) (hα : α < α')
    (hα' : K.IsOperationClass Kd eMc α') (hα'₁ : α' ≤ K.B₃ * K.a₁v) (hb : 0 ≤ b)
    (hB₁ : ∀ i (hi : i ≤ S.k), ∀ c ∈ D.layerBonds i hi, c ∉ S₂ i → B i c = 0)
    (hB₂ : ∀ i (hi : i ≤ S.k), ∀ c ∈ D.layerBonds i hi, c ∈ S₂ i → ‖LieSpace.val (B i c)‖ ≤ b)
    (hsum : summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ R * (L : ℝ) ^ e) {E : Finset (Site S.size)}
    (hE : E ⊆ SmallFieldBlocks.detB D.toDomSeq)
    (hS₂ : ∀ i (hi : i ≤ S.k), ∀ c ∈ D.layerBonds i hi, c ∈ S₂ i → ∀ y ∈ bondEnds c,
      (S.cells i hi).centre y ∈ E)
    {w : Site S.size × Fin 4 × Fin 4 → ℝ} (hw : ∀ p ∈ plaquettesIn Z.sites, |w p| ≤ 1) {β D₀ : ℝ}
    (hβ : 0 ≤ β) (hU₀β : ∀ p ∈ plaquettesIn Z.sites, w p ≠ 0 →
      (plaqDev U₀ p : ℝ) ≤ β * (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 2)
    (hfar : ∀ p ∈ plaquettesIn Z.sites, w p ≠ 0 → ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ y ∈ E,
      D₀ ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) y) :
    ‖fderiv ℂ (fun A ↦ plaquetteActionOn Z.sites w
        (expMul ((S.spacing 0 : ℝ) : ℂ) A U₀.toConfig)) 0
        (D.supportBackgroundDeriv hG Z.sites V₀ U₀ ρ B₆ (D.lieRows hG B))‖ ≤
      240 * (L : ℝ) ^ 4 * Q.Cc * summationC1 L (1 / 2) (Q.δ₂ / 2) * #E * β * b *
        Real.exp (-(Q.δ₂ / 4 * D₀)) := by
  obtain rfl := hD.L_eq
  have hCc := Q.Cc_nonneg
  have hδ₂ : 0 < Q.δ₂ / 2 := half_pos Q.δ₂_pos
  rcases E.eq_empty_or_nonempty with hE₀ | hE₀
  · -- without bonds in `S₂` the field vanishes on the layers
    have hS (i) (hi : i ≤ S.k) (c) (hc : c ∈ D.layerBonds i hi) : c ∉ S₂ i := fun hcS ↦ by
      have := hS₂ i hi c hc hcS _ (Sym2.mem_mk_left _ _)
      rw [hE₀] at this
      exact notMem_empty _ this
    refine (hQ.norm_fderiv_plaquetteActionOn_le hD heMc hR h hρ hU₀ hα hα' hα'₁ le_rfl hB₁
      (S₂ := S₂) (fun i hi c hc hcS ↦ absurd hcS (hS i hi c hc)) w (d := 0)
        fun _ _ _ _ _ i hi c hc hcS ↦ absurd hcS (hS i hi c hc)).trans_eq ?_
    simp [hE₀]
  -- the weighted distance of a plaquette from `E`
  obtain ⟨d, hd, hd'⟩ : ∃ d : Site S.size × Fin 4 × Fin 4 → ℝ,
      (∀ p, ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ y ∈ E,
        d p ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) y) ∧
      ∀ p, ∃ z ∈ plaqCorners p.1 p.2.1 p.2.2, ∃ y ∈ E,
        D.siteDist (SmallFieldBlocks.bc D.toDomSeq z) y = d p := by
    refine ⟨fun p ↦ (plaqCorners p.1 p.2.1 p.2.2 ×ˢ E).inf'
      (Finset.Nonempty.product ⟨p.1, mem_plaqCorners_self ..⟩ hE₀) fun q ↦
        D.siteDist (SmallFieldBlocks.bc D.toDomSeq q.1) q.2, fun p z hz y hy ↦ ?_, fun p ↦ ?_⟩
    · exact inf'_le (fun q : Site S.size × Site S.size ↦
        D.siteDist (SmallFieldBlocks.bc D.toDomSeq q.1) q.2) (mk_mem_product hz hy)
    · obtain ⟨q, hq, hpq⟩ := exists_mem_eq_inf'
        (Finset.Nonempty.product ⟨p.1, mem_plaqCorners_self p.1 p.2.1 p.2.2⟩ hE₀)
          fun q ↦ D.siteDist (SmallFieldBlocks.bc D.toDomSeq q.1) q.2
      exact ⟨q.1, (mem_product.1 hq).1, q.2, (mem_product.1 hq).2, hpq.symm⟩
  refine (hQ.norm_fderiv_plaquetteActionOn_le hD heMc hR h hρ hU₀ hα hα' hα'₁ hb hB₁ hB₂ w (d := d)
    fun p _ _ z hz i hi c hc hcS y hy ↦ hd p z hz _ (hS₂ i hi c hc hcS y hy)).trans ?_
  have key := D.sum_abs_mul_exp_mul_plaqMinLayer_le hδ₂ hsum
    (fun p hp ↦ (mem_plaquettesIn.1 hp).1) hw hE (d := d) (D₀ := D₀)
    (fun p _ _ ↦ (hd' p).imp fun z h ↦ h.imp_right fun h ↦ h.imp fun y h ↦ h.imp_right le_of_eq)
    fun p hp hwp ↦ by
      obtain ⟨z, hz, y, hy, hpy⟩ := hd' p
      exact hpy ▸ hfar p hp hwp z hz y hy
  calc _ ≤ 10 * Q.Cc * b * ∑ p ∈ plaquettesIn Z.sites, β * (|w p| * Real.exp (-(Q.δ₂ / 2 * d p)) *
        (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 4) := by
        gcongr 10 * Q.Cc * b * ?_
        refine sum_le_sum fun p hp ↦ ?_
        by_cases hwp : w p = 0
        · simp [hwp]
        refine (mul_le_mul_of_nonneg_left (hU₀β p hp hwp) (by positivity)).trans_eq (by ring)
    _ ≤ 10 * Q.Cc * b * (β * (24 * (S.L : ℝ) ^ 4 * #E * summationC1 S.L (1 / 2) (Q.δ₂ / 2) *
          Real.exp (-(Q.δ₂ / 2 / 2 * D₀)))) := by
        rw [← mul_sum]
        gcongr
    _ = _ := by
        rw [show Q.δ₂ / 2 / 2 = Q.δ₂ / 4 by ring]
        ring

end MinimiserConstants

end CoreLean.WilsonLoop
