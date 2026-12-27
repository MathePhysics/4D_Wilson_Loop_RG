module

public import CoreLean.WilsonLoop.Core.BoxFirstOrderComparison
public import CoreLean.WilsonLoop.Core.FarPlaquetteBound
public import CoreLean.WilsonLoop.Core.FarPlaquetteReal

/-!
# The first order of one plaquette at real data — `prop:wilson-local-complex`, (B1)(ii)

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:wilson-local-complex`, Step B,
(B1)(ii), and of `prop:wilson-terms`, step (5b).  Let `X` be a small and old component, and `(V, U)`
a base of the background field of the last sequence `{Ω^X_i}` on `X`.  The first order of the action
in a field `β` on the bonds is a sum over the plaquettes.  The part of one plaquette is estimated
in two ways:

* by the exponential of the weighted distance of the plaquette from the bonds with `β ≠ 0`;
* for two bases whose data agree away from the old region, the difference of the two parts by the
  exponential of the weighted distance of the plaquette from the old region.

Both follow from the values of the action at the data `e^{itβ}V` and at `V`, by a difference
quotient with a step `t` which depends on the plaquette.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.actionFirstOrder`: the first order of the action with a weight.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.actionFirstOrder_eq_sum`: the first order as a sum.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_actionFirstOrder_single_le`: one
  plaquette, at one base.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_actionFirstOrder_single_sub_le`: one
  plaquette, at two bases.

## References

* Core, `prop:wilson-local-complex` (Step B, (B1)(ii)), `prop:wilson-terms` (step (5b)),
  `thm:background-field`(iii), `prop:comparison`(ii).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup SequenceIndex RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-! ### The first order -/

section FirstOrder

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- **The first order of the action in the fluctuation field** (Core, `prop:wilson-terms`, steps
(3)--(5)): `d/dt A_W(w, e^{ia₀tK}U₀)|_{t=0}`, where `K` is the part of the first order in the rows
`B` of the background field at the base `(V₀, U₀)`, with the radius `r` and the bound `B₆`. -/
def DomainSeq.actionFirstOrder (D : DomainSeq S e he R) (hG : G.LieInput) (W : Finset (Site S.size))
    (V₀ : Data G S) (U₀ : GField G S.size) (r B₆ : ℝ) (w : Site S.size × Fin 4 × Fin 4 → ℝ)
    (B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  fderiv ℂ (fun A ↦ plaquetteActionOn W w (expMul ((S.spacing 0 : ℝ) : ℂ) A U₀.toConfig)) 0
    (D.supportBackgroundDeriv hG W V₀ U₀ r B₆ B)

variable {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)} {V₀ : Data G S}
  {U₀ : GField G S.size} {r B₆ : ℝ}

/-- The first order is homogeneous in the rows. -/
theorem DomainSeq.actionFirstOrder_smul (w : Site S.size × Fin 4 × Fin 4 → ℝ) (c : ℂ)
    (B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) :
    D.actionFirstOrder hG W V₀ U₀ r B₆ w (c • B) =
      c * D.actionFirstOrder hG W V₀ U₀ r B₆ w B := by
  rw [actionFirstOrder, supportBackgroundDeriv_smul, map_smul, smul_eq_mul, actionFirstOrder]

/-- The first order is the sum of those of the plaquettes. -/
theorem DomainSeq.actionFirstOrder_eq_sum (w : Site S.size × Fin 4 × Fin 4 → ℝ)
    (B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) :
    D.actionFirstOrder hG W V₀ U₀ r B₆ w B = ∑ p ∈ plaquettesIn W,
      (w p : ℂ) * D.actionFirstOrder hG W V₀ U₀ r B₆ (Pi.single p 1) B := by
  rw [actionFirstOrder, fderiv_plaquetteActionOn_expMul]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [actionFirstOrder, smul_eq_mul]
  simp only [plaquetteActionOn_single hp]

end FirstOrder

/-! ### One plaquette -/

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The term of one plaquette to the first order** (Core, the proof of `prop:wilson-terms`, steps
(3)--(5)): `exists_norm_action_expMul_sub_fderiv_le` for the weight `1` at one plaquette `p` and the
data `e^{itβ}V`, where `‖β‖ ≤ m` and `0 < tm < ε`.  The second order is at most
`C₁ (tm)² (a₀/a_{j(p)})⁴`. -/
theorem HasSupportMovedMinimiser.exists_norm_actionTerm_expMul_sub_le
    (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ ε₀ Cr C₁ : ℝ, 0 < ε₀ ∧ 1 ≤ Cr ∧ 0 ≤ C₁ ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ {V : Data G C.toScales} {U : GField G C.size},
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        ((C.pi n ℓ.ord_le).unionSites X) V ε →
      IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) ((C.pi n ℓ.ord_le).unionSites X)
        𝔫.cubeTest.hG 𝔫.cubeTest.a₀v V (SupportField.restrict _ U) →
      ∀ {β : ∀ i, Fin 4 × Site (C.cellNum i) → LieSpace 𝔫.cubeTest.hG} {m t : ℝ}, 0 < m → 0 < t →
      t * m < ε → (∀ i b, ‖LieSpace.val (β i b)‖ ≤ m) →
      (∀ i b, ‖LieSpace.val ((t • β) i b)‖ ≤ t * m) ∧
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        ((C.pi n ℓ.ord_le).unionSites X) (Data.expMul 𝔫.cubeTest.hG (t • β) V) (Cr * ε) ∧
      ∀ {p : Site C.size × Fin 4 × Fin 4}, p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) →
      ‖actionTerm ((hX.localMinimiser hL 𝔫 P.depth
              (Data.expMul 𝔫.cubeTest.hG (t • β) V)).extend 1).toConfig p.2.1 p.2.2 p.1 -
          actionTerm ((hX.localMinimiser hL 𝔫 P.depth V).extend 1).toConfig p.2.1 p.2.2 p.1 -
          t * (hX.stageLocalSeq hL 𝔫 P.depth).actionFirstOrder 𝔫.cubeTest.hG
            ((C.pi n ℓ.ord_le).unionSites X) V U (Kd.Cd * ε) Kd.B₆ (Pi.single p 1)
            ((hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β)‖ ≤
        C₁ * (t * m) ^ 2 * (C.spacing 0 / C.spacing
          ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p)) ^ 4 := by
  obtain ⟨ε₀, Cr, C₁, hε₀, hCr, hC₁, Hbase⟩ := hS.exists_norm_action_expMul_sub_fderiv_le hMc
  refine ⟨ε₀, Cr, C₁, hε₀, hCr, hC₁, ?_⟩
  intro C hL 𝔫 h𝔫 n ℓ P X hX ε hε hεε₀ V U hV hU β m t hm ht hs hβ
  have hβt (i b) : ‖LieSpace.val ((t • β) i b)‖ ≤ t * m := by
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (hβ i b) ht.le
  obtain ⟨hreg, hexp⟩ := Hbase C hL 𝔫 h𝔫 n ℓ P X hX ε hε hεε₀ V U hV hU (t • β) (t * m)
    (by positivity) hs hβt
  refine ⟨hβt, hreg, fun {p} hp ↦ ?_⟩
  obtain ⟨hact, hexp⟩ := hexp (Pi.single p 1)
  have hrows : (hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG (t • β) =
      (t : ℂ) • (hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β := by
    rw [map_smul, Complex.coe_smul]
  have hsum : ∑ q ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
      |(Pi.single p 1 : Site C.size × Fin 4 × Fin 4 → ℝ) q| * (C.spacing 0 / C.spacing
        ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer q)) ^ 4 =
      (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p)) ^ 4 := by
    rw [sum_eq_single_of_mem p hp fun q _ hq ↦ by rw [Pi.single_eq_of_ne hq, abs_zero, zero_mul],
      Pi.single_eq_same, abs_one, one_mul]
  rw [hsum, hact, plaquetteActionOn_single hp, plaquetteActionOn_single hp, hrows] at hexp
  rw [← DomainSeq.actionFirstOrder_smul]
  exact hexp

/-- **The first order of one plaquette at one base** (Core, the proof of `prop:wilson-terms`, step
(5b)): there are `δ > 0` and `ϱ`, depending on the numbers `K` and `Kd` only, and for `M_c ≥ ϱ`
there are `ε₀ > 0` and `C₀ ≥ 0`, which depend on none of `M`, the lattice, the label and the fields,
with the following property.  Let the data `V` be regular on `X` for `{Ω^X_i}` with the constant
`ε ≤ ε₀`, let `U` be minimal for them, and let `β` be a field on the bonds with values in `𝔤` and
`‖β‖ ≤ m`.  Let `p` be a plaquette in `X`, based at `x`, and let the weighted distance of the block
of `x` from the bonds with `β ≠ 0` be at least `d ≥ 0`.  Then the part of `p` in the first order in
`β` at the base `(V, U)` is at most `C₀ m (a₀/a_{j(p)})⁴ e^{-½δd}`. -/
theorem HasSupportMovedMinimiser.exists_norm_actionFirstOrder_single_le
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ ϱ : ℝ, 0 < δ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∃ ε₀ C₀ : ℝ, 0 < ε₀ ∧ 0 ≤ C₀ ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ {V : Data G C.toScales} {U : GField G C.size},
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        ((C.pi n ℓ.ord_le).unionSites X) V ε →
      IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) ((C.pi n ℓ.ord_le).unionSites X)
        𝔫.cubeTest.hG 𝔫.cubeTest.a₀v V (SupportField.restrict _ U) →
      ∀ {β : ∀ i, Fin 4 × Site (C.cellNum i) → LieSpace 𝔫.cubeTest.hG} {m : ℝ}, 0 < m →
      (∀ i b, ‖LieSpace.val (β i b)‖ ≤ m) →
      ∀ {p : Site C.size × Fin 4 × Fin 4}, p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) →
      ∀ {d : ℝ}, 0 ≤ d →
      (∀ b, (hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β b ≠ 0 →
        d ≤ (hX.stageLocalSeq hL 𝔫 P.depth).siteDist
          (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq p.1)
          ((hX.stageLocalSeq hL 𝔫 P.depth).lbondCentre b)) →
      ‖(hX.stageLocalSeq hL 𝔫 P.depth).actionFirstOrder 𝔫.cubeTest.hG
          ((C.pi n ℓ.ord_le).unionSites X) V U (Kd.Cd * ε) Kd.B₆ (Pi.single p 1)
          ((hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β)‖ ≤
        C₀ * m * (C.spacing 0 / C.spacing
          ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p)) ^ 4 * Real.exp (-(δ / 2 * d)) := by
  obtain ⟨δ, C₂, ϱ, c, hδ, hC₂, hc, Hcrit⟩ := hS.exists_norm_actionTerm_critical_sub_le hK
  refine ⟨δ, ϱ, hδ, fun {eMc} hMc hϱ ↦ ?_⟩
  obtain ⟨ε₀, Cr, C₁, hε₀, hCr, hC₁, Hbase⟩ := hS.exists_norm_actionTerm_expMul_sub_le hMc
  have ha₁ := K.a₁v_pos
  refine ⟨min (min ε₀ 1) (min c (K.a₁v / Cr)), C₂ + C₁, by positivity, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 n ℓ P X hX ε hε hεle V U hV hU β m hm hβ p hp d hd₀ hd
  simp only [le_min_iff] at hεle
  obtain ⟨⟨hεε₀, hε₁⟩, hεc, hεa⟩ := hεle
  rw [le_div_iff₀ (by linarith)] at hεa
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(δ / 2 * d)) := ⟨_, rfl⟩
  have hE₀ : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hE₁ : E ≤ 1 := by
    rw [hE, Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hE₂ : Real.exp (-(δ * d)) = E * E := by
    rw [hE, ← Real.exp_add]
    congr 1
    ring
  -- the step of the difference quotient
  obtain ⟨s, hs⟩ : ∃ s, s = ε / 2 * E := ⟨_, rfl⟩
  have hs₀ : 0 < s := by rw [hs]; positivity
  have hsE : s ≤ ε / 2 := by
    rw [hs]
    exact mul_le_of_le_one_right (by positivity) hE₁
  obtain ⟨t, ht⟩ : ∃ t, t = s / m := ⟨_, rfl⟩
  have ht₀ : 0 < t := by rw [ht]; positivity
  have htm : t * m = s := by rw [ht, div_mul_cancel₀ _ hm.ne']
  obtain ⟨hβt, hreg, hexp⟩ := Hbase h𝔫 hε hεε₀ hV hU hm ht₀ (by linarith) hβ (hX := hX) (hL := hL)
  have hexp := hexp hp
  rw [htm] at hβt hexp
  have hβn : ‖(hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG (t • β)‖ ≤ s :=
    (pi_norm_le_iff_of_nonneg hs₀.le).2 fun _ ↦ hβt _ _
  have hcrit {W : Data G C.toScales} (hW : IsRegularData 𝔫.cubeTest.hr
      (hX.stageLocalSeq hL 𝔫 P.depth) ((C.pi n ℓ.ord_le).unionSites X) W (Cr * ε)) :
      IsCritical 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) ((C.pi n ℓ.ord_le).unionSites X)
        𝔫.cubeTest.hG 𝔫.cubeTest.a₀v W
        (SupportField.restrict _ ((hX.localMinimiser hL 𝔫 P.depth W).extend 1)) := by
    rw [SupportField.restrict_extend]
    exact (Label.IsSmallOld.isCritical_localMinimiser h𝔫 (by linarith) hW).1
  have hεCr : ε ≤ Cr * ε := le_mul_of_one_le_left hε.le hCr
  have hloc := Hcrit hMc hϱ h𝔫 (h𝔫.stageSupport hX hL P.depth) rfl (hV.mono hεc)
    (hcrit (hV.mono hεCr)) (hcrit hreg) hs₀.le (by linarith) hβn
    ⟨fun _ _ _ _ _ _ ↦ rfl⟩ hp (d := d) fun b hb ↦ hd b fun h₀ ↦ hb (by
      rw [map_smul, Pi.smul_apply, h₀, smul_zero])
  -- the quotient
  obtain ⟨T, hT⟩ : ∃ T, T = (hX.stageLocalSeq hL 𝔫 P.depth).actionFirstOrder 𝔫.cubeTest.hG
    ((C.pi n ℓ.ord_le).unionSites X) V U (Kd.Cd * ε) Kd.B₆ (Pi.single p 1)
    ((hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (C.spacing 0 / C.spacing
    ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p)) ^ 4 := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  have hsc : (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq.sc p.1)) ^ 4 ≤
      q := by
    have := C.spacing_pos 0
    have := C.spacing_pos ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p)
    have := C.spacing_pos ((hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq.sc p.1)
    have := C.spacing_monotone ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer_le_sc
      (mem_plaqCorners_self p.1 p.2.1 p.2.2))
    rw [hq]
    gcongr
  rw [← hT, ← hq] at hexp ⊢
  rw [← hE]
  refine le_of_mul_le_mul_left ?_ ht₀
  have hEE : E * E ≤ E := mul_le_of_le_one_right hE₀.le hE₁
  have hsE' : s ≤ E := by
    rw [hs]
    exact mul_le_of_le_one_left hE₀.le (by linarith)
  calc t * ‖T‖ = ‖(t : ℂ) * T‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀.le]
    _ ≤ C₂ * s * q * (E * E) + C₁ * s ^ 2 * q := by
        rw [hE₂] at hloc
        refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hloc.trans ?_)
          ((norm_sub_rev _ _).trans_le hexp))
        gcongr
    _ = t * (m * (C₂ * (E * E) + C₁ * s) * q) := by rw [← htm]; ring
    _ ≤ t * (m * (C₂ * E + C₁ * E) * q) := by gcongr
    _ = _ := by ring

/-- **The first orders of one plaquette at two bases** (Core, the proof of `prop:wilson-terms`, step
(5b), "The comparison on `Y`", and of `prop:wilson-local-complex`, Step B, (B1)(ii)): there are
`δ > 0` and `ϱ`, depending on the numbers `K` and `Kd` only, and for `M_c ≥ ϱ` there are `ε₀ > 0`
and `C₀ ≥ 0`, which depend on none of `M`, the lattice, the label and the fields, with the following
property.  Let the data `V₁` and `V₂` be regular on `X` for `{Ω^X_i}` with the constant `ε ≤ ε₀` and
agree on the bonds of the layers with no end in `W_h^{∼1}`, let `U₁` and `U₂` be minimal for them,
and let `β` be a field on the bonds with values in `𝔤` and `‖β‖ ≤ m`.  Let `p` be a plaquette in
`X ∩ (W_h^{∼1})ᶜ`, based at `x` of the layer `i` of `{Ω^Y_i}`, and let the weighted distance of the
block of `x` from the boundary bonds in `boxHoleRim` be at least `d ≥ 0`.  Then the parts of `p` in
the first orders in `β` at the two bases differ by at most `C₀ (m/ε) (a₀/a_i)⁴ e^{-½δd}`. -/
theorem HasSupportMovedMinimiser.exists_norm_actionFirstOrder_single_sub_le
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ ϱ : ℝ, 0 < δ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∃ ε₀ C₀ : ℝ, 0 < ε₀ ∧ 0 ≤ C₀ ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ {V₁ V₂ : Data G C.toScales} {U₁ U₂ : GField G C.size},
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        ((C.pi n ℓ.ord_le).unionSites X) V₁ ε →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        ((C.pi n ℓ.ord_le).unionSites X) V₂ ε →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi,
        b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → V₂ i b.1 b.2 = V₁ i b.1 b.2) →
      IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) ((C.pi n ℓ.ord_le).unionSites X)
        𝔫.cubeTest.hG 𝔫.cubeTest.a₀v V₁ (SupportField.restrict _ U₁) →
      IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) ((C.pi n ℓ.ord_le).unionSites X)
        𝔫.cubeTest.hG 𝔫.cubeTest.a₀v V₂ (SupportField.restrict _ U₂) →
      ∀ {β : ∀ i, Fin 4 × Site (C.cellNum i) → LieSpace 𝔫.cubeTest.hG} {m : ℝ}, 0 < m →
      (∀ i b, ‖LieSpace.val (β i b)‖ ≤ m) →
      ∀ {p : Site C.size × Fin 4 × Fin 4},
      p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.oldNbhd X (P.oldOrder n) 1)ᶜ) →
      ∀ {d : ℝ}, 0 ≤ d → (∀ i (hi : i ≤ C.k) b, C.IsBoundaryBond ((P.oldOrder_le n).trans ℓ.ord_le)
          (ℓ.boxHoleRim P.toOperationParams X 𝔫.cubeTest.eMc) hi b →
        d ≤ (hX.boxHoleSeq hL 𝔫).siteDist
          (SmallFieldBlocks.bc (hX.boxHoleSeq hL 𝔫).toDomSeq p.1) ((C.cells i hi).centre b.2)) →
      ‖(hX.stageLocalSeq hL 𝔫 P.depth).actionFirstOrder 𝔫.cubeTest.hG
            ((C.pi n ℓ.ord_le).unionSites X) V₁ U₁ (Kd.Cd * ε) Kd.B₆ (Pi.single p 1)
            ((hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β) -
          (hX.stageLocalSeq hL 𝔫 P.depth).actionFirstOrder 𝔫.cubeTest.hG
            ((C.pi n ℓ.ord_le).unionSites X) V₂ U₂ (Kd.Cd * ε) Kd.B₆ (Pi.single p 1)
            ((hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β)‖ ≤
        C₀ * (m / ε) * (C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc p.1)) ^ 4 *
          Real.exp (-(δ / 2 * d)) := by
  obtain ⟨δ, C₂, ϱ, c, hδ, hC₂, hc, Hpair⟩ := hS.exists_norm_actionTerm_isLastStagePair_sub_le hK
  refine ⟨δ, ϱ, hδ, fun {eMc} hMc hϱ ↦ ?_⟩
  obtain ⟨ε₀, Cr, C₁, hε₀, hCr, hC₁, Hbase⟩ := hS.exists_norm_actionTerm_expMul_sub_le hMc
  have hCr₀ : 0 < Cr := by linarith
  refine ⟨min (min ε₀ 1) (c / Cr), 4 * C₂ + C₁ * (L : ℝ) ^ 4, by positivity, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε hε hεle V₁ V₂ U₁ U₂ hV₁ hV₂ hV hU₁ hU₂ β m hm hβ p hp d hd₀ hd
  simp only [le_min_iff] at hεle
  obtain ⟨⟨hεε₀, hε₁⟩, hεc⟩ := hεle
  rw [le_div_iff₀ hCr₀] at hεc
  obtain ⟨hlt, hpY⟩ := mem_plaquettesIn.1 hp
  have hpX : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) :=
    mem_plaquettesIn.2 ⟨hlt, hpY.trans inter_subset_left⟩
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(δ / 2 * d)) := ⟨_, rfl⟩
  have hE₀ : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hE₁ : E ≤ 1 := by
    rw [hE, Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hE₂ : Real.exp (-(δ * d)) = E * E := by
    rw [hE, ← Real.exp_add]
    congr 1
    ring
  -- the step of the difference quotient
  obtain ⟨t, ht⟩ : ∃ t, t = ε / 2 * E / m := ⟨_, rfl⟩
  have ht₀ : 0 < t := by rw [ht]; positivity
  have htm : t * m = ε / 2 * E := by rw [ht, div_mul_cancel₀ _ hm.ne']
  have hs : t * m < ε := by
    rw [htm]
    exact (mul_le_of_le_one_right (by positivity) hE₁).trans_lt (by linarith)
  obtain ⟨-, hreg₁, hexp₁⟩ := Hbase h𝔫 hε hεε₀ hV₁ hU₁ hm ht₀ hs hβ (hX := hX) (hL := hL)
  obtain ⟨-, hreg₂, hexp₂⟩ := Hbase h𝔫 hε hεε₀ hV₂ hU₂ hm ht₀ hs hβ (hX := hX) (hL := hL)
  have hexp₁ := hexp₁ hpX
  have hexp₂ := hexp₂ hpX
  have hεCr : ε ≤ Cr * ε := le_mul_of_one_le_left hε.le hCr
  have hpair {W₁ W₂ : Data G C.toScales} (h₁ : IsRegularData 𝔫.cubeTest.hr
        (hX.stageLocalSeq hL 𝔫 P.depth) ((C.pi n ℓ.ord_le).unionSites X) W₁ (Cr * ε))
      (h₂ : IsRegularData 𝔫.cubeTest.hr
        (hX.stageLocalSeq hL 𝔫 P.depth) ((C.pi n ℓ.ord_le).unionSites X) W₂ (Cr * ε))
      (h : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi,
        b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → W₂ i b.1 b.2 = W₁ i b.1 b.2) :=
    Hpair hMc hϱ h𝔫 h𝔱 (a := Cr * ε) (F₁ := (hX.localMinimiser hL 𝔫 P.depth W₁).extend 1)
      (F₂ := (hX.localMinimiser hL 𝔫 P.depth W₂).extend 1)
      { nonneg := by positivity
        isRegularData_left := h₁
        isRegularData_right := h₂
        data_eq := h
        restrict_left := SupportField.restrict_extend _ _
        restrict_right := SupportField.restrict_extend _ _ } (by linarith) hp hd
  have hd₁ := hpair (hV₁.mono hεCr) (hV₂.mono hεCr) hV
  have hd₂ := hpair hreg₁ hreg₂ fun i hi b hb hbW ↦ by
    rw [Data.expMul_apply, Data.expMul_apply, hV i hi b hb hbW]
  -- the factors of the layers
  obtain ⟨q, hq⟩ : ∃ q, q =
    (C.spacing 0 / C.spacing ((hX.boxHoleSeq hL 𝔫).toDomSeq.sc p.1)) ^ 4 := ⟨_, rfl⟩
  have hq₀ : 0 ≤ q := by rw [hq]; positivity
  have hmin : (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p)) ^ 4 ≤
      (L : ℝ) ^ 4 * q := by
    have h₁ := (hX.stageLocalSeq hL 𝔫 P.depth).spacing_div_plaqMinLayer_pow_le hlt.ne
      (mem_plaqCorners_self ..)
    rw [h𝔫.L_eq] at h₁
    rw [hq]
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (DomainSeq.spacing_div_pow_le_of_Ω_subset _ (hX.boxHoleSeq_Ω_subset hL 𝔫)) (by positivity))
  rw [← hq, hE₂] at hd₁ hd₂
  rw [← hq, ← hE]
  refine le_of_mul_le_mul_left ((mul_norm_sub_le_of_expansions ht₀.le hd₁ hd₂
    (hexp₁.trans (mul_le_mul_of_nonneg_left hmin (by positivity)))
    (hexp₂.trans (mul_le_mul_of_nonneg_left hmin (by positivity)))).trans ?_) ht₀
  have hε₂ : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₁
  have htm' : t * (m / ε) = E / 2 := by
    rw [mul_div_assoc', htm]
    field_simp
  calc _ = 2 * C₂ * q * (E * E) + ε ^ 2 * (C₁ * (L : ℝ) ^ 4 * q * (E * E)) / 2 := by
        rw [htm]; ring
    _ ≤ 2 * C₂ * q * (E * E) + 1 * (C₁ * (L : ℝ) ^ 4 * q * (E * E)) / 2 := by gcongr
    _ = t * (m / ε) * ((4 * C₂ + C₁ * (L : ℝ) ^ 4) * q * E) := by rw [htm']; ring
    _ = _ := by ring

end CoreLean.WilsonLoop
