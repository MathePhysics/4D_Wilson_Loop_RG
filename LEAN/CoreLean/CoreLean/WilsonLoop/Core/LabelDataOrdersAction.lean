module

public import CoreLean.DA2
public import CoreLean.WilsonLoop.Core.LabelDataComplex
public import CoreLean.WilsonLoop.Core.PlaquetteActionOn
public import CoreLean.WilsonLoop.Core.StepLayerIncrement

/-!
# The action of the lumped configuration — Core `cor:label-data-orders`(i)

## Main definitions

* `DomainSeq.plaqMinLayer` is the lowest layer index among the corners of a plaquette.
* `DomainSeq.scaledSiteCount` counts the sites of each layer in its own units.

## Main statements

* `DomainSeq.plaqDev_le_of_le_plaqMinLayer` reads the estimate of `lem:label-data-real`(ii) at the
  scale of a domain.
* `DomainSeq.IsMovedConfig.norm_plaquetteActionOn_sub_le` bounds the change in the weighted
  action on any set of sites under a move controlled separately in value and gradient.
* `Label.IsSmallOld.IsMovedStage.norm_plaquetteActionOn_sub_le` applies this to stage zero at a
  point of the polydisc. It assumes the estimate of `lem:label-data-real`(ii) on the plaquettes
  of nonzero weight. For weights supported in `𝖷_⋆`,
  `HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_lumped_sub_le` in
  `Core/LumpedActionReal.lean` derives the estimate from `lem:label-data-real`(ii).

## Implementation notes

The weights here are on plaquettes. The centre estimate need not hold for all six plaquettes
at a given site. We use the disc estimate behind `weighted_action_bound` with `ζ = 1`, directly
between its centre and the point `τ = 1`. This gives the factor `6 · 21 ≤ 180` without integration.

## References

* Core, `cor:label-data-orders`(i), `lem:label-data-real`(ii), `lem:label-data-complex`,
  `eq:separation`, `lem:weighted-action`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo DirectAction

variable {N m : ℕ} [NeZero m] {G : GaugeGroup N}

/-- From a bound per plaquette to a bound per site in Core `cor:label-data-orders`(i).
At most six positive plaquettes are based at a site. Only plaquettes of nonzero weight need
satisfy the bound, which may depend on the base point, as the bound of the weight may. -/
theorem norm_plaquetteActionOn_sub_le_sum {W : Finset (Site m)}
    {w : Site m × Fin 4 × Fin 4 → ℝ} {w₀ : Site m → ℝ} (hw₀ : ∀ x ∈ W, 0 ≤ w₀ x)
    (hw : ∀ p ∈ plaquettesIn W, |w p| ≤ w₀ p.1)
    {U V : Config N m} {M : Site m → ℝ} (hM : ∀ x ∈ W, 0 ≤ M x)
    (h : ∀ p ∈ plaquettesIn W, w p ≠ 0 →
      ‖actionTerm U p.2.1 p.2.2 p.1 - actionTerm V p.2.1 p.2.2 p.1‖ ≤ M p.1) :
    ‖plaquetteActionOn W w U - plaquetteActionOn W w V‖ ≤ ∑ x ∈ W, 6 * w₀ x * M x := by
  let pairs := univ.filter fun d : Fin 4 × Fin 4 ↦ d.1 < d.2
  have hcard : #pairs = 6 := by decide
  have hsub : plaquettesIn W ⊆ W ×ˢ pairs := by
    intro p hp
    obtain ⟨hlt, hW⟩ := mem_plaquettesIn.1 hp
    exact mem_product.2 ⟨hW (mem_plaqCorners_self ..), mem_filter.2 ⟨mem_univ _, hlt⟩⟩
  rw [plaquetteActionOn, plaquetteActionOn, ← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ plaquettesIn W, w₀ p.1 * M p.1 := by
      refine norm_sum_le_of_le _ fun p hp ↦ ?_
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      by_cases hwp : w p = 0
      · rw [hwp, abs_zero, zero_mul]
        exact mul_nonneg (hw₀ _ (mem_product.1 (hsub hp)).1) (hM _ (mem_product.1 (hsub hp)).1)
      exact mul_le_mul (hw p hp) (h p hp hwp) (norm_nonneg _) (hw₀ _ (mem_product.1 (hsub hp)).1)
    _ ≤ ∑ p ∈ W ×ˢ pairs, w₀ p.1 * M p.1 :=
      sum_le_sum_of_subset_of_nonneg hsub fun p hp _ ↦
        mul_nonneg (hw₀ _ (mem_product.1 hp).1) (hM _ (mem_product.1 hp).1)
    _ = _ := by simp [sum_product, hcard, mul_assoc]

variable [NeZero N]

/-- **The change of the action of one plaquette along a complex move** (Core,
`lem:weighted-action`, the disc estimate at `t = 0`, `τ = 1`, `ζ = 1`), with separate bounds on
the form at the corners and its gradient at the base. -/
theorem norm_actionTerm_moveC_sub_le (V : GField G m) (H : Form1 N m)
    {η a h α : ℝ} (hη : 0 < η) (ha : η ≤ a) (hh : 0 ≤ h) (hα : 0 ≤ α)
    (hsm : Real.sqrt N * α ≤ 1 / 512) (hρ : 2 * h ≤ 1 / 512)
    (x : Site m) (μ ν : Fin 4) (hP : (plaqDev V (x, μ, ν) : ℝ) ≤ α * (η / a) ^ 2)
    (hH : ∀ y ∈ plaqCorners x μ ν, ∀ σ, a * ‖H σ y‖ ≤ h)
    (hD : ∀ σ τ, a ^ 2 * ‖Dfw (η : ℂ) V.toConfig σ (H τ) x‖ ≤ h) :
    ‖actionTerm (moveC V.toConfig ((η : ℂ) • H)) μ ν x - actionTerm V.toConfig μ ν x‖ ≤
      21 * (2 * h) * (Real.sqrt N * α + 10 * (2 * h)) * (η / a) ^ 4 := by
  have hAd (σ : Fin 4) (Z : Matrix (Fin N) (Fin N) ℂ) :
      ‖Ad (V.toConfig σ x) Z‖ ≤ 2 * ‖Z‖ := by
    rw [GField.toConfig_apply, G.opNorm_Ad (V σ x).property]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  have hx := hH x (mem_plaqCorners_self ..)
  have hζ : 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 := ⟨zero_le_one, le_rfl⟩
  have hΔ : |(1 : ℝ) - 1| ≤ 0 * η / a := by simp
  have hb := plaquette_disc_bound (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) V.toConfig H
    (fun _ ↦ 1) hη ha hh (le_refl 0) hα hsm (by simpa using hρ) μ ν x (hAd μ) (hAd ν)
    hP (hx μ) (hH _ (by simp [plaqCorners]) ν) (hH _ (by simp [plaqCorners]) μ) (hx ν)
    (hD μ ν) (hD ν μ) hζ hζ hζ hΔ hΔ
    (t := 0) (τ := 1) (by simp) (by simp)
  have h₁ : zform 0 1 (fun _ ↦ 1) H = H := by funext σ y; simp [zform]
  have h₀ : zform 0 0 (fun _ ↦ 1) H = 0 := by funext σ y; simp [zform]
  rw [h₁, h₀, RetainedSmallField.expMul_zero', RetainedSmallField.SignedPerm.expMul_eq_moveC,
    add_zero] at hb
  exact hb

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-- The index `j(p)` of Core `lem:label-data-real`(ii), the least index of a layer containing a
corner of `p`. -/
def plaqMinLayer (p : Site S.size × Fin 4 × Fin 4) : ℕ :=
  (plaqCorners p.1 p.2.1 p.2.2).inf' ⟨p.1, mem_plaqCorners_self ..⟩ D.toDomSeq.sc

/-- The least layer index of Core `lem:label-data-real`(ii) is at most that of each corner. -/
theorem plaqMinLayer_le_sc {p : Site S.size × Fin 4 × Fin 4} {y : Site S.size}
    (hy : y ∈ plaqCorners p.1 p.2.1 p.2.2) : D.plaqMinLayer p ≤ D.toDomSeq.sc y :=
  inf'_le _ hy

/-- **The layers of two corners of a plaquette differ by at most one**, by separation (Core,
`eq:separation`). -/
theorem sc_le_succ_of_mem_plaqCorners [NeZero R] {p : Site S.size × Fin 4 × Fin 4}
    (hp : p.2.1 ≠ p.2.2) {y z : Site S.size} (hy : y ∈ plaqCorners p.1 p.2.1 p.2.2)
    (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) : D.toDomSeq.sc z ≤ D.toDomSeq.sc y + 1 := by
  have hRM : 1 ≤ D.toDomSeq.RM := by
    rw [toDomSeq_RM]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (NeZero.ne R) (pow_pos S.L_pos _).ne')
  exact D.toDomSeq.sc_le_succ_of_mem_plaqCorners hRM hp hy hz

/-- By separation (Core `eq:separation`), a plaquette based in layer `i` has `j(p) ≥ i - 1`.
Together with `plaqMinLayer_le_sc` at the base, this puts `j(p)` in `{i - 1, i}` as needed
in `cor:label-data-orders`(i). It is the minimum that matters here, since another corner may
lie in layer `i + 1`. -/
theorem sc_le_plaqMinLayer_add_one [NeZero R] {p : Site S.size × Fin 4 × Fin 4}
    (hp : p.2.1 ≠ p.2.2) : D.toDomSeq.sc p.1 ≤ D.plaqMinLayer p + 1 := by
  refine Nat.sub_le_iff_le_add.1 (le_inf' _ _ fun y hy ↦ Nat.sub_le_iff_le_add.2 ?_)
  exact D.sc_le_succ_of_mem_plaqCorners hp hy (mem_plaqCorners_self ..)

/-- A plaquette with all corners in the domain `Ω_j` has `j(p) ≥ j` (Core,
`lem:label-data-real`(ii)). -/
theorem le_plaqMinLayer {j : ℕ} {p : Site S.size × Fin 4 × Fin 4}
    (hp : plaqCorners p.1 p.2.1 p.2.2 ⊆ D.Ω j) : j ≤ D.plaqMinLayer p :=
  le_inf' _ _ fun y hy ↦ (D.toDomSeq.mem_iff y j).1 (D.mem_toDomSeq_Ω.2 (hp hy))

omit [NeZero N] in
/-- On the domain of scale `j` the plaquette estimate of `lem:label-data-real`(ii) holds in units of
`a_j`, in either orientation (Core). -/
theorem plaqDev_le_of_le_plaqMinLayer {V : GField G S.size} {W : Finset (Site S.size)} {t : ℝ}
    (ht : 0 ≤ t) (hV : ∀ p ∈ plaquettesIn W, (plaqDev V p : ℝ) ≤
      t * (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 2)
    {j : ℕ} {x : Site S.size} {μ ν : Fin 4} (hx : plaqCorners x μ ν ⊆ W)
    (hΩ : plaqCorners x μ ν ⊆ D.Ω j) :
    (plaqDev V (x, μ, ν) : ℝ) ≤ t * (S.spacing 0 / S.spacing j) ^ 2 := by
  refine plaqDev_le_of_forall_mem_plaquettesIn (by positivity) (fun p hp ↦ ?_)
    (subset_inter hx hΩ)
  have h₀ := S.spacing_pos 0
  have hj := S.spacing_pos j
  have hp₀ := S.spacing_pos (D.plaqMinLayer p)
  refine (hV p (plaquettesIn_mono inter_subset_left hp)).trans ?_
  gcongr
  exact S.spacing_monotone (D.le_plaqMinLayer
    ((mem_plaquettesIn.1 hp).2.trans inter_subset_right))

/-- `𝒩ˢ_X` of Core `cor:label-data-orders`, for any set of fine sites and any sequence.
The sites of layer `i` are counted with weight `(a₀/a_i)⁴`. -/
def scaledSiteCount (W : Finset (Site S.size)) : ℝ :=
  ∑ i ∈ range (S.k + 1), (#{x ∈ W | D.toDomSeq.sc x = i} : ℝ) *
    (S.spacing 0 / S.spacing i) ^ 4

/-- The layer sum of Core `cor:label-data-orders` as a sum over the sites of the support. -/
theorem scaledSiteCount_eq_sum (W : Finset (Site S.size)) :
    D.scaledSiteCount W = ∑ x ∈ W, (S.spacing 0 / S.spacing (D.toDomSeq.sc x)) ^ 4 := by
  rw [← sum_fiberwise_of_maps_to (g := D.toDomSeq.sc) (t := range (S.k + 1))
    (fun x _ ↦ mem_range.2 (Nat.lt_succ_of_le (D.toDomSeq.sc_le x)))]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2]

variable [NeZero R] {D}

/-- The change of the action in Core `cor:label-data-orders`(i) for a moved configuration on
any sequence. The weight may have either sign. The centre estimate at the least corner layer
is needed only on its support, and only the sites of a set `T` which contains the base points of the
support are counted. The two smallness assumptions are those of `lem:weighted-action`
at `α = L²t_X` and `ρ = 2L²t`. -/
theorem IsMovedConfig.norm_plaquetteActionOn_sub_le {V : GField G S.size} {t s : ℝ}
    {U : Config N S.size} (hm : D.IsMovedConfig V t s U)
    {W T : Finset (Site S.size)} {w : Site S.size × Fin 4 × Fin 4 → ℝ} {w₀ tX : ℝ}
    (hw₀ : 0 ≤ w₀) (hw : ∀ p ∈ plaquettesIn W, |w p| ≤ w₀)
    (hT : ∀ p ∈ plaquettesIn W, w p ≠ 0 → p.1 ∈ T) (htX : 0 ≤ tX)
    (hP : ∀ p ∈ plaquettesIn W, w p ≠ 0 →
      (plaqDev V p : ℝ) ≤ tX * (S.spacing 0 / S.spacing (D.plaqMinLayer p)) ^ 2)
    (hsm : Real.sqrt N * ((S.L : ℝ) ^ 2 * tX) ≤ 1 / 512)
    (hρ : 2 * ((S.L : ℝ) ^ 2 * t) ≤ 1 / 512) :
    ‖plaquetteActionOn W w U - plaquetteActionOn W w V.toConfig‖ ≤
      180 * w₀ * D.scaledSiteCount T * (2 * ((S.L : ℝ) ^ 2 * t)) *
        (Real.sqrt N * ((S.L : ℝ) ^ 2 * tX) + 10 * (2 * ((S.L : ℝ) ^ 2 * t))) := by
  obtain ⟨H, u, hform, hH, hD, -⟩ := hm.exists_form
  obtain rfl := hform.eq_of_univ
  rw [plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := u) (fun _ _ ↦ rfl)]
  have ht : 0 ≤ t := (mul_nonneg (S.spacing_pos _).le (norm_nonneg _)).trans (hH 0 0)
  have hL : 1 ≤ (S.L : ℝ) := by exact_mod_cast S.L_pos
  set ρ := 2 * ((S.L : ℝ) ^ 2 * t)
  set α := (S.L : ℝ) ^ 2 * tX
  let M (x : Site S.size) := if x ∈ T then 21 * ρ * (Real.sqrt N * α + 10 * ρ) *
    (S.spacing 0 / S.spacing (D.toDomSeq.sc x)) ^ 4 else 0
  have hM (x) (_ : x ∈ W) : 0 ≤ M x := by unfold M; positivity
  refine (norm_plaquetteActionOn_sub_le_sum (w₀ := fun _ ↦ w₀) (fun _ _ ↦ hw₀) hw hM ?_).trans ?_
  · intro p hp hwp
    have hi := D.sc_le_plaqMinLayer_add_one (p := p) (mem_plaquettesIn.1 hp).1.ne
    refine (norm_actionTerm_moveC_sub_le V H (S.spacing_pos 0)
      (S.spacing_monotone (Nat.zero_le (D.toDomSeq.sc p.1))) (by positivity) (by positivity)
      hsm hρ p.1 p.2.1 p.2.2 ?_ ?_ ?_).trans_eq (ite_eq_left (hT p hp hwp)).symm
    · -- Replace the least corner layer by the layer at the base, at cost L².
      refine (hP p hp hwp).trans ?_
      rw [← S.spacing_zero_div_succ_sq_mul]
      calc
        _ = α * (S.spacing 0 / S.spacing (D.plaqMinLayer p + 1)) ^ 2 := by unfold α; ring
        _ ≤ _ := by
          have h₀ := S.spacing_pos 0
          have ha := S.spacing_pos (D.toDomSeq.sc p.1)
          have hj := S.spacing_pos (D.plaqMinLayer p + 1)
          gcongr
          exact S.spacing_monotone hi
    · -- The shifted values of the form cost at most one factor L.
      intro y hy σ
      have ha := S.spacing_monotone (hi.trans (Nat.succ_le_succ
        (D.plaqMinLayer_le_sc (p := p) hy)))
      rw [S.spacing_succ] at ha
      calc
        _ ≤ S.L * S.spacing (D.toDomSeq.sc y) * ‖H σ y‖ := by gcongr
        _ ≤ S.L * t := by rw [mul_assoc]; gcongr; exact hH σ y
        _ ≤ (S.L : ℝ) ^ 2 * t := by gcongr; exact le_self_pow₀ hL (by decide)
    · intro σ τ
      exact (hD σ τ p.1).trans (le_mul_of_one_le_left ht (one_le_pow₀ hL))
  · rw [D.scaledSiteCount_eq_sum, mul_sum, sum_mul, sum_mul]
    simp only [M, mul_ite, mul_zero, sum_ite_mem]
    refine (sum_le_sum_of_subset_of_nonneg inter_subset_right
      fun _ _ _ ↦ by positivity).trans (sum_le_sum fun x _ ↦ ?_)
    calc
      _ = 126 * (w₀ * (S.spacing 0 / S.spacing (D.toDomSeq.sc x)) ^ 4 * ρ *
          (Real.sqrt N * α + 10 * ρ)) := by ring
      _ ≤ 180 * _ := by gcongr; norm_num
      _ = _ := by ring

end DomainSeq

/-- **The action of the lumped configuration** (Core `cor:label-data-orders`(i)).
At stage zero of `lem:label-data-complex`, take `ρ_⋄ = 2L²B₆b₀` and the two smallness conditions
for small `γ` explicitly. We assume `lem:label-data-real`(ii) at the centre wherever the weight
is nonzero, and count the sites of a set `T` which contains the base points of these plaquettes
(`𝒩ˢ_X` for `T = X`). For plaquettes in `𝖷_⋆`, see
`HasSupportMovedMinimiser.exists_norm_plaquetteActionOn_lumped_sub_le` in
`Core/LumpedActionReal.lean`, which discharges this hypothesis by `lem:label-data-real`(ii). -/
theorem Label.IsSmallOld.IsMovedStage.norm_plaquetteActionOn_sub_le
    {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L}
    [CompactSpace G.carrier] {𝔫 : StageNumbers C G} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}
    {W : ComplexData N C.toScales} {A : Label.StageForms N C n P} {B₆ Cgm b₀ tX w₀ : ℝ}
    (hm : hX.IsMovedStage hL 𝔫 Z W A B₆ Cgm 0 b₀)
    {w : Site C.size × Fin 4 × Fin 4 → ℝ} (hw₀ : 0 ≤ w₀)
    (hw : ∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), 0 ≤ w p ∧ w p ≤ w₀)
    {T : Finset (Site C.size)}
    (hT : ∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), w p ≠ 0 → p.1 ∈ T)
    (htX : 0 ≤ tX)
    (hP : ∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), w p ≠ 0 →
      (plaqDev (Z.field 0) p : ℝ) ≤ tX *
        (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 0).plaqMinLayer p)) ^ 2)
    (hsm : Real.sqrt N * ((C.L : ℝ) ^ 2 * tX) ≤ 1 / 512)
    (hρ : 2 * ((C.L : ℝ) ^ 2 * (B₆ * b₀)) ≤ 1 / 512) :
    ‖plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w (hX.pairLabelConfig hL 𝔫 Z W A 0) -
      plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w (Z.field 0).toConfig‖ ≤
      180 * w₀ * (hX.stageLocalSeq hL 𝔫 0).scaledSiteCount T *
        (2 * ((C.L : ℝ) ^ 2 * (B₆ * b₀))) *
        (Real.sqrt N * ((C.L : ℝ) ^ 2 * tX) + 10 * (2 * ((C.L : ℝ) ^ 2 * (B₆ * b₀)))) := by
  exact hm.isMovedConfig.norm_plaquetteActionOn_sub_le hw₀
    (fun p hp ↦ by rw [abs_of_nonneg (hw p hp).1]; exact (hw p hp).2) hT htX hP hsm hρ

end CoreLean.WilsonLoop
