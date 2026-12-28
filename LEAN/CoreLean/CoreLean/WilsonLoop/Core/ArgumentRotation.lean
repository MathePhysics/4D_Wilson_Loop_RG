module

public import CoreLean.WilsonLoop.Core.ArgumentGauge
public import CoreLean.WilsonLoop.Core.VanishingTerms

/-!
# The rotation of the third configuration in the gauge of its argument

The third configuration of the chain at a pair (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`), in
the gauge of its argument, is `ĉ₁ = W₁^{r̂}` with `r̂ = u_𝐔⁻¹ k₁` (`Core/ArgumentGauge.lean`).  This
file proves the estimates for `r̂` in `lem:argument-gauge`(i), (ii) conditional on block bounds
and a factorisation at the determining points. It also proves the last inequality of
`lem:component-rotation` from bounds on the individual factors at a single site.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.IsFrameNearArgument`: the data of the proof of `lem:argument-gauge`
  at the sites of a set, with their bounds.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_anchorBound_relativeGauge`: the transformation of a small
  move of a small complex move of a gauge field, relative to the latter, is near the identity.
* `CoreLean.WilsonLoop.DomainSeq.exists_anchorBound_argumentGauge`: `u_W` is near the identity for a
  small move `W` of a field in the axial gauge.
* `CoreLean.WilsonLoop.DomainSeq.exists_anchorBound_argumentRotation`: `‖r̂(x)^{±1} - 1‖ ≤ K m(x)`
  and `‖Ad_{r̂(x)}^{±1}‖ ≤ 1 + 3K m(x)` under `IsFrameNearArgument` and `m(x) ≤ ρ`.
* `CoreLean.WilsonLoop.adBound_list_prod`: `‖Ad_t^{±1}‖ ≤ 1 + 4ⁿ ε` for a product `t` of `n` factors
  in `G` or within `0 ≤ ε ≤ 1` of the identity together with their inverses.
* `CoreLean.WilsonLoop.adBound_list_prod_of_room`: `eq:rotation-bound` for such a product, from
  `eq:component-rotation-room`.

## Implementation notes

* **One bound for (i) and (ii).**  The clauses differ only in the bound of the sources, a multiple
  of `𝔑(x)` in (i) and of `ν₁ 2^{-(n-m)} ρ_{0,m}` in the layer `m` in (ii).  So the bound is
  a function `m` of the site here.
* **The estimate.** For the transformation `g` of `W` relative to `V`, at the determining point
  `y` of the block of `x`, the identity is `u_W(x) = g(y)⁻¹ u_V(x) g(x)`. The complex move estimate
  `exists_move_of_move_chart` gives control of `g` over `V`. This replaces the Schwarz lemma
  argument in the Core. We only need the case `A'' = 0` of `eq:argument-lipschitz`, with an
  existential constant. The block constants depend on `G` and `L`. The Core also allows dependence
  on `β_d` for the chain estimates.
* **Remaining inputs.** Applying the block bound to the third frame requires
  `IsFrameNearArgument`, including the adjoint bound for `k₁`, and the source estimates of
  `prop:chain-excess` and `prop:membership-moves`(ii). To deduce `eq:component-rotation` for the
  actual `t`, one still needs its factors and their bounds in terms of `λ(x) E` from
  `prop:third-configuration`, `prop:third-pair` and `prop:third-inside`.

## References

* Core `lem:argument-gauge`(i), (ii), `eq:argument-rotation`, `eq:argument-lipschitz`,
  `eq:argument-block`, `eq:argument-inside`, `lem:gauged-bound`, `lem:component-rotation`,
  `eq:component-rotation`, `eq:component-rotation-room`, `eq:rotation-bound`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Finset

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Products of transformations near the identity -/

namespace AnchorBound

variable {V W : (Matrix (Fin N) (Fin N) ℂ)ˣ} {a b K : ℝ}

theorem nonneg (h : AnchorBound W a) : 0 ≤ a := (norm_nonneg _).trans h.1

theorem mono (hab : a ≤ b) (h : AnchorBound W a) : AnchorBound W b :=
  ⟨h.1.trans hab, h.2.trans hab⟩

/-- A matrix near the identity with its inverse, from the bound of the matrix alone. -/
theorem of_norm_sub_one_le (h : ‖(W : Mat) - 1‖ ≤ a) (ha : a ≤ 1 / 2) : AnchorBound W (2 * a) :=
  ⟨h.trans (by linarith [(norm_nonneg _).trans h]), Units.norm_inv_sub_one_le_two_mul W h ha⟩

/-- Products of matrices near the identity (Core, the proof of `lem:argument-gauge`). -/
theorem mul (hV : AnchorBound V a) (hW : AnchorBound W b) (ha : a ≤ 1) (hb : b ≤ 1) :
    AnchorBound (V * W) (2 * (a + b)) := by
  have key {X Y : Mat} {c d : ℝ} (hX : ‖X - 1‖ ≤ c) (hY : ‖Y - 1‖ ≤ d) (hd : d ≤ 1) :
      ‖X * Y - 1‖ ≤ 2 * (c + d) := by
    have hc := (norm_nonneg _).trans hX
    have h := List.norm_prod_sub_one_le [X, Y]
    simp only [List.prod_cons, List.prod_nil, List.map_cons, List.map_nil, mul_one] at h
    refine h.trans (le_trans (b := (1 + c) * (1 + d) - 1) (by gcongr) ?_)
    linarith only [(norm_nonneg _).trans hY, mul_le_mul_of_nonneg_left hd hc]
  refine ⟨key hV.1 hW.1 hb, ?_⟩
  rw [mul_inv_rev, Units.val_mul, add_comm]
  exact key hW.2 hV.2 ha

/-- Conjugation by a matrix `V` with `‖V‖‖V⁻¹‖ ≤ K`. -/
theorem conj (hW : AnchorBound W a) (hV : ‖(V : Mat)‖ * ‖((V⁻¹ : GLN) : Mat)‖ ≤ K) :
    AnchorBound (V⁻¹ * W * V) (K * a) := by
  have hV' : ‖((V⁻¹ : GLN) : Mat)‖ * ‖((V⁻¹⁻¹ : GLN) : Mat)‖ ≤ K := by
    rwa [inv_inv, mul_comm]
  have key {X : GLN} (hX : ‖(X : Mat) - 1‖ ≤ a) :
      ‖((V⁻¹ * X * V : GLN) : Mat) - 1‖ ≤ K * a := by
    simpa only [inv_inv, Units.val_mul] using Units.norm_conj_sub_one_le V⁻¹ hV' hX
  refine ⟨key hW.1, ?_⟩
  rw [show (V⁻¹ * W * V)⁻¹ = V⁻¹ * W⁻¹ * V by group]
  exact key hW.2

variable [NeZero N]

/-- `‖Ad_W^{±1}‖ ≤ 1 + 3a` for `‖W^{±1} - 1‖ ≤ a ≤ 1` (Core, the proof of
`lem:argument-gauge`(ii)). -/
theorem adBound_three_mul (hW : AnchorBound W a) (ha : a ≤ 1) : AdBound W (1 + 3 * a) :=
  hW.adBound (by nlinarith [hW.nonneg])

/-- `‖W‖‖W⁻¹‖ ≤ 2` for `‖W - 1‖ ≤ 1/4`. -/
theorem norm_mul_norm_inv_le_two (hW : AnchorBound W a) (ha : a ≤ 1 / 4) :
    ‖(W : Mat)‖ * ‖((W⁻¹ : GLN) : Mat)‖ ≤ 2 :=
  Units.norm_mul_norm_inv_le_two norm_one.le W (hW.1.trans ha)

end AnchorBound

namespace DomainSeq

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
  RetainedAdmissiblePair PairConcrete AverageHolo RelativeAverage RetainedGaugedBound
  SmallFieldBlocks

variable [NeZero N]

/-- **A small move of a small move, on a block** (Core, `lem:gauged-bound`): there are `ρ > 0` and
`C ≥ 1`, depending on `G` and `L` only, with the following property.  Let `U` be a gauge field with
`|U(∂p) - 1| ≤ ρ (a₀/a_j)²` at the plaquettes in a block of the scale `a_j`, and let
`a_j|A| ≤ ρ`, with `A` in `𝔤^c`, and `a_j|H| ≤ t ≤ ρ` on its bonds.  Then on the block the mean
transports of `V = e^{ia₀A}U` and of `e^{ia₀H}V` are in their charts, and the transformation of the
latter relative to `V` is within `C t` of `1`. -/
theorem exists_anchorBound_relativeGauge (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R) (p : BPt D.toSeqDom) (U : GField G S.size)
      (A H : Form1 N S.size) (t : ℝ), 0 ≤ t → t ≤ ρ →
      (∀ q ∈ plaquettesIn (D.blockSites p),
        (plaqDev U q : ℝ) ≤ ρ * (S.spacing 0 / S.spacing p.val.1) ^ 2) →
      (∀ b ∈ bondsIn (D.blockSites p),
        A b.1 b.2 ∈ G.lieC ∧ S.spacing p.val.1 * ‖A b.1 b.2‖ ≤ ρ) →
      (∀ b ∈ bondsIn (D.blockSites p), S.spacing p.val.1 * ‖H b.1 b.2‖ ≤ t) →
      (∀ j < p.val.1, BlockTransportChart D.toSeqDom .mean p j (averaged D.toSeqDom
          ((expMul (S.spacing 0 : ℂ) A U.toConfig).cast D.size_eq_N0) j) ∧
        BlockTransportChart D.toSeqDom .mean p j (averaged D.toSeqDom
          ((expMul (S.spacing 0 : ℂ) H (expMul (S.spacing 0 : ℂ) A U.toConfig)).cast
            D.size_eq_N0) j)) ∧
      ∀ x ∈ D.blockSites p, AnchorBound (D.relativeGauge (expMul (S.spacing 0 : ℂ) A U.toConfig)
        (expMul (S.spacing 0 : ℂ) H (expMul (S.spacing 0 : ℂ) A U.toConfig)) x) (C * t) := by
  by_cases hL : 1 ≤ (L - 1) / 2
  swap
  · exact ⟨1, 1, one_pos, le_rfl, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨ρ, C, hρ, hC, h⟩ := exists_move_of_move_chart G G.isClosed_mats ((L - 1) / 2) hL
    (r₀ := 1 / 4096) (by norm_num)
  refine ⟨min ρ (1 / (2 * C)), max 1 (2 * C), by positivity, le_max_left _ _, ?_⟩
  intro S hS e he R _ D p U A H t ht htρ hU hA hH
  subst hS
  rw [le_min_iff] at htρ
  have hCt : C * t ≤ 1 / 2 := by
    have := (le_div_iff₀ (by positivity)).1 htρ.2
    linarith
  obtain ⟨hchart, hn⟩ := h D.toSeqDom rfl p (U.toConfig.cast D.size_eq_N0)
    (Form1.cast D.size_eq_N0 A) (Form1.cast D.size_eq_N0 H) ρ ρ t
    (by rw [← GField.toConfig_cast]; exact GField.isGField_toConfig _) hρ.le le_rfl hρ.le le_rfl ht
    htρ.1
    (fun μ ν z _ ↦ hs_plaq_cast_le_of_forall_mem_plaquettesIn hρ.le (fun q hq ↦ (hU q hq).trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))) μ ν z)
    (D.sp_toSeqDom p.val.1 ▸ forall_cast_of_forall_mem_bondsIn
      (P := fun X ↦ X ∈ G.lieC ∧ S.spacing p.val.1 * ‖X‖ ≤ ρ)
      fun b hb ↦ ⟨(hA b hb).1, (hA b hb).2.trans (min_le_left _ _)⟩)
    (D.sp_toSeqDom p.val.1 ▸ forall_cast_of_forall_mem_bondsIn
      (P := fun X ↦ S.spacing p.val.1 * ‖X‖ ≤ t) hH)
  have hA' := RetainedSmallField.SignedPerm.expMul_eq_moveC (S.spacing 0 : ℂ) A U.toConfig
  have hH' := RetainedSmallField.SignedPerm.expMul_eq_moveC (S.spacing 0 : ℂ) H
    (expMul (S.spacing 0 : ℂ) A U.toConfig)
  rw [moveC_cast_aC_smul, ← hA', moveC_cast_aC_smul, ← hH'] at hchart hn
  have hchart := admissiblePair_analyticChart_of_groupChart D.toSeqDom p _ _ (by norm_num) le_rfl
    hchart
  refine ⟨fun j hj ↦ ⟨(hchart j hj).2.2.2.1, (hchart j hj).2.2.2.2.1⟩, fun x hx ↦ ?_⟩
  exact (AnchorBound.of_norm_sub_one_le (hn _ (mem_blockSites_iff.1 hx)) hCt).mono (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht)

/-- **`u_W` is near the identity for a small move `W` of a field in the axial gauge** (Core,
`eq:argument-lipschitz` with `A'' = 0`), on a block: there are `ρ > 0` and `K ≥ 1`, depending on `G`
and `L` only, such that for a gauge field `U` in the axial gauge with `|U(∂p) - 1| ≤ ρ (a₀/a_j)²`
and for `W = e^{ia₀A}U` on the block with `a_j|A| ≤ t ≤ ρ` and `0 ≤ t`, we have
`‖u_W^{±1} - 1‖ ≤ K t`. This estimate allows arbitrary matrix forms `A`. -/
theorem exists_anchorBound_argumentGauge (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R) (p : BPt D.toSeqDom) (U : GField G S.size)
      (A : Form1 N S.size) (W : Config N S.size) (t : ℝ), 0 ≤ t → t ≤ ρ →
      AxialOnBlock D.toSeqDom p (U.toConfig.cast D.size_eq_N0) →
      (∀ q ∈ plaquettesIn (D.blockSites p),
        (plaqDev U q : ℝ) ≤ ρ * (S.spacing 0 / S.spacing p.val.1) ^ 2) →
      (∀ b ∈ bondsIn (D.blockSites p), S.spacing p.val.1 * ‖A b.1 b.2‖ ≤ t) →
      EqOnBondsIn (D.blockSites p) W (expMul (S.spacing 0 : ℂ) A U.toConfig) →
      ∀ x ∈ D.blockSites p, AnchorBound (D.argumentGauge W x) (K * t) := by
  obtain ⟨ρ, C, hρ, hC, h⟩ := exists_anchorBound_relativeGauge G L
  have hC₀ : 0 < C := by linarith
  refine ⟨min ρ (1 / C), 4 * C, by positivity, by linarith, ?_⟩
  intro S hS e he R _ D p U A W t ht htρ hU hP hA hW x hx
  rw [le_min_iff, le_div_iff₀ hC₀] at htρ
  have hCt : C * t ≤ 1 := by linarith [htρ.2]
  have key := (h hS D p U 0 A t ht htρ.1 (fun q hq ↦ (hP q hq).trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
    (fun b _ ↦ ⟨G.lie_subset_lieC G.zero_mem_lie, by simpa using hρ.le⟩) hA).2
  rw [expMul_zero_left] at key
  rw [argumentGauge_congr hW hx, argumentGauge_eq_relativeGauge U.toConfig,
    argumentGauge_eq_one hU hx, one_mul]
  exact ((key _ (bc_mem_blockSites hx)).inv.mul (key x hx) hCt hCt).mono (by linarith)

/-! ### The rotation -/

/-- **The data of `lem:argument-gauge` at the sites of a set `Y`** (Core, the proof of the lemma),
for a sequence `D`, as that of the label, and one with smaller domains `D'`, as the localised one.
At a site `x` they concern the block of `D` which contains `x`, of the scale `a_j`, and its block of
`D'`.  All the bounds are the number `ρ`, and a function `m` of the site.

* `U` is the gauge field of the base, `V = e^{ia₀A}U` the argument (`𝐔` in the Core),
  `W₁ = e^{ia₀E}V` the frame of the configuration `W₁^k` (`E` is `𝔡` in the Core), and
  `W₂ = e^{ia₀B}V` the configuration `e^{ia₀𝐇'₁}W₂` of the boundary
  bonds.
* `h`, `γ` and `g` are the factors of `k` at the point `y'` of the determining set of `D'`:
  `k(y') = h(y) γ(y) u_{W₂}(y') g(y')⁻¹`, where `y` is the determining point of `D`. These
  correspond to `h`, `g_𝐇` and `g₁` in the boundary case in the Core. At `y' = y` the factor
  `u_{W₂}(y)` is `1`. The interior formula is recovered by taking `γ(y) = 1`. -/
structure IsFrameNearArgument {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT}
    {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R'] (D : DomainSeq S e he R)
    (D' : DomainSeq S e' he' R') (ρ : ℝ) (Y : Finset (Site S.size)) (U : GField G S.size)
    (A E B : Form1 N S.size) (V W₁ W₂ : Config N S.size) (k h γ g : Site S.size → GLN)
    (m : Site S.size → ℝ) : Prop where
  /-- The base has small plaquettes. -/
  plaqDev_le : ∀ x ∈ Y, ∀ q ∈ plaquettesIn (D.blockSites (D.blockPoint x)),
    (plaqDev U q : ℝ) ≤ ρ * (S.spacing 0 / S.spacing (D.blockPoint x).val.1) ^ 2
  /-- The base is in the axial gauge. -/
  axialOnBlock : ∀ x ∈ Y,
    AxialOnBlock D.toSeqDom (D.blockPoint x) (U.toConfig.cast D.size_eq_N0)
  /-- The argument is a small complex move of the base. -/
  form_le : ∀ x ∈ Y, ∀ b ∈ bondsIn (D.blockSites (D.blockPoint x)),
    A b.1 b.2 ∈ G.lieC ∧ S.spacing (D.blockPoint x).val.1 * ‖A b.1 b.2‖ ≤ ρ
  argument_eq : ∀ x ∈ Y, EqOnBondsIn (D.blockSites (D.blockPoint x)) V
    (expMul (S.spacing 0 : ℂ) A U.toConfig)
  /-- The excess of the frame. -/
  excess_le : ∀ x ∈ Y, ∀ b ∈ bondsIn (D.blockSites (D.blockPoint x)),
    S.spacing (D.blockPoint x).val.1 * ‖E b.1 b.2‖ ≤ m x
  frame_eq : ∀ x ∈ Y, EqOnBondsIn (D.blockSites (D.blockPoint x)) W₁
    (expMul (S.spacing 0 : ℂ) E V)
  /-- The field of the configuration of the boundary bonds over the argument. -/
  boundary_le : ∀ x ∈ Y, ∀ b ∈ bondsIn (D.blockSites (D.blockPoint x)),
    S.spacing (D.blockPoint x).val.1 * ‖B b.1 b.2‖ ≤ m x
  boundary_eq : ∀ x ∈ Y, EqOnBondsIn (D.blockSites (D.blockPoint x)) W₂
    (expMul (S.spacing 0 : ℂ) B V)
  /-- The configuration `W₁^k` is in the axial gauge of `D'`. -/
  axialOnBlock_gauge : ∀ x ∈ Y,
    AxialOnBlock D'.toSeqDom (D'.blockPoint x) ((W₁.gauge k).cast D'.size_eq_N0)
  norm_Ad_le : ∀ x ∈ Y, ∀ z ∈ D'.blockSites (D'.blockPoint x), ∀ X, ‖Ad (k z) X‖ ≤ 2 * ‖X‖
  /-- The factors of `k` at the points of the determining set of `D'`. -/
  eq_factors : ∀ x ∈ Y, k (bc D'.toDomSeq x) = h (bc D.toDomSeq x) * γ (bc D.toDomSeq x) *
    D.argumentGauge W₂ (bc D'.toDomSeq x) * (g (bc D'.toDomSeq x))⁻¹
  anchorBound_h : ∀ x ∈ Y, AnchorBound (h (bc D.toDomSeq x)) (m x)
  anchorBound_γ : ∀ x ∈ Y, AnchorBound (γ (bc D.toDomSeq x)) (m x)
  anchorBound_g : ∀ x ∈ Y, AnchorBound (g (bc D'.toDomSeq x)) (m x)

/-- **The rotation `r̂ = u_V⁻¹ k` is near the identity** (Core, `lem:argument-gauge`(i), (ii), with
the estimates of its proof): there are `ρ > 0` and `K ≥ 1`, depending on `G` and `L` only, such that
under the hypotheses `IsFrameNearArgument`, with the domains of `D'` in those of `D`, and for
`m ≤ ρ`, `‖r̂(x)^{±1} - 1‖ ≤ K m(x)` and `‖Ad_{r̂(x)}^{±1}‖ ≤ 1 + 3K m(x)` on `Y`.

The function `m` stands for the bounds of the sources of the chain: in (i) it is a multiple of
`𝔑(x)`, and in (ii) of `ν₁ 2^{-(n-m)} ρ_{0,m}` in the layer `m`. -/
theorem exists_anchorBound_argumentRotation (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → ∀ {e e' : ℕ} {he : e ≤ S.mT}
      {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R'] {D : DomainSeq S e he R}
      {D' : DomainSeq S e' he' R'}, (∀ j, D'.Ω j ⊆ D.Ω j) → ∀ {Y : Finset (Site S.size)}
      {U : GField G S.size} {A E B : Form1 N S.size} {V W₁ W₂ : Config N S.size}
      {k h γ g : Site S.size → GLN} {m : Site S.size → ℝ},
      IsFrameNearArgument D D' ρ Y U A E B V W₁ W₂ k h γ g m → ∀ x ∈ Y, m x ≤ ρ →
      AnchorBound (D.argumentRotation V k x) (K * m x) ∧
        AdBound (D.argumentRotation V k x) (1 + 3 * (K * m x)) := by
  obtain ⟨ρ₁, C₁, hρ₁, hC₁, hrel⟩ := exists_anchorBound_relativeGauge G L
  obtain ⟨ρ₂, C₂, hρ₂, hC₂, harg⟩ := exists_anchorBound_argumentGauge G L
  have hC₁₀ : 0 < C₁ := by linarith
  have hC₂₀ : 0 < C₂ := by linarith
  refine ⟨min (min ρ₁ ρ₂) (min (1 / (1000 * C₁)) (1 / (4 * C₂))), 1000 * C₁, by positivity,
    by linarith, ?_⟩
  intro S hS e e' he he' R R' _ _ D D' hΩ Y U A E B V W₁ W₂ k h γ g m H x hx hmρ
  set ρ := min (min ρ₁ ρ₂) (min (1 / (1000 * C₁)) (1 / (4 * C₂))) with hρ_def
  have hρρ₁ : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρρ₂ : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hρC₁ : ρ * (1000 * C₁) ≤ 1 := (le_div_iff₀ (by positivity)).1
    ((min_le_right _ _).trans (min_le_left _ _))
  have hρC₂ : ρ * (4 * C₂) ≤ 1 := (le_div_iff₀ (by positivity)).1
    ((min_le_right _ _).trans (min_le_right _ _))
  have hρ₀ : 0 ≤ ρ := by positivity
  have hm₀ : 0 ≤ m x := (H.anchorBound_h x hx).nonneg
  -- the blocks
  set p := D.blockPoint x with hp
  have hxp : x ∈ D.blockSites p := mem_blockSites_blockPoint x
  have hxp' : x ∈ D'.blockSites (D'.blockPoint x) := mem_blockSites_blockPoint x
  obtain ⟨hle, hsub⟩ := blockSites_subset hΩ hxp'
  have hy := bc_mem_blockSites hxp
  have hy' := hsub (bc_mem_blockSites hxp')
  -- the three transformations `u`
  have hP (ρ' : ℝ) (h' : ρ ≤ ρ') (q) (hq : q ∈ plaquettesIn (D.blockSites p)) :
      (plaqDev U q : ℝ) ≤ ρ' * (S.spacing 0 / S.spacing p.val.1) ^ 2 :=
    (H.plaqDev_le x hx q hq).trans (mul_le_mul_of_nonneg_right h' (sq_nonneg _))
  have hv (z) (hz : z ∈ D.blockSites p) : AnchorBound (D.argumentGauge V z) (1 / 4) :=
    (harg hS D p U A V ρ hρ₀ hρρ₂ (H.axialOnBlock x hx) (hP ρ₂ hρρ₂)
      (fun b hb ↦ (H.form_le x hx b hb).2) (H.argument_eq x hx) z hz).mono (by linarith)
  have hrel' (F : Form1 N S.size) := hrel hS D p U A F (m x) hm₀ (hmρ.trans hρρ₁) (hP ρ₁ hρρ₁)
    fun b hb ↦ ⟨(H.form_le x hx b hb).1, (H.form_le x hx b hb).2.trans hρρ₁⟩
  set V' := expMul (S.spacing 0 : ℂ) A U.toConfig with hV'_def
  have hV' : EqOnBondsIn (D.blockSites p) V V' := H.argument_eq x hx
  have hconf {W : Config N S.size} {F : Form1 N S.size}
      (hW : EqOnBondsIn (D.blockSites p) W (expMul (S.spacing 0 : ℂ) F V)) :
      EqOnBondsIn (D.blockSites p) W (expMul (S.spacing 0 : ℂ) F V') := fun b hb ↦
    (hW b hb).trans (congrArg (expU _ * ·) (hV' b hb))
  have hW₁ := hconf (H.frame_eq x hx)
  have hW₂ := hconf (H.boundary_eq x hx)
  obtain ⟨hchart, hr₁⟩ := hrel' E (H.excess_le x hx)
  have hr₂ := (hrel' B (H.boundary_le x hx)).2
  have hu {W : Config N S.size} {F : Form1 N S.size}
      (hW : EqOnBondsIn (D.blockSites p) W (expMul (S.spacing 0 : ℂ) F V')) {z : Site S.size}
      (hz : z ∈ D.blockSites p) : D.argumentGauge W z =
        (D.relativeGauge V' (expMul (S.spacing 0 : ℂ) F V') (bc D.toDomSeq x))⁻¹ *
          (D.argumentGauge V z * D.relativeGauge V' (expMul (S.spacing 0 : ℂ) F V') z) := by
    rw [argumentGauge_congr hW hz, argumentGauge_eq_relativeGauge V',
      ← argumentGauge_congr hV' hz, bc_eq_of_mem_blockSites hz, ← bc_eq_of_mem_blockSites hxp]
  -- the transformation `k` inside the block
  have hk : k x = k (bc D'.toDomSeq x) *
      ((D.argumentGauge W₁ (bc D'.toDomSeq x))⁻¹ * D.argumentGauge W₁ x) := by
    have hax : AxialOnBlock D'.toSeqDom (D'.blockPoint x)
        (((expMul (S.spacing 0 : ℂ) E V').gauge k).cast D'.size_eq_N0) := by
      refine axialOnBlock_congr (H.axialOnBlock_gauge x hx) (agreesOnDeterminingBlock_cast ?_)
      intro b hb
      simp only [Config.gauge, hW₁ b (bondsIn_mono hsub hb)]
    have hfol := ((axialOnBlock_gauge_iff (fun j hj ↦ blockTransportChart_of_subset hsub hj
      (hchart j (hj.trans_le hle)).2) (H.norm_Ad_le x hx)).1 hax).congr_config
        fun b hb ↦ (hW₁ b (bondsIn_mono hsub hb)).symm
    rw [hfol.eq_mul_argumentGauge hxp', argumentGauge_eq_mul_of_Ω_subset hΩ W₁ x,
      inv_mul_cancel_left]
  -- the rotation as a product of factors near the identity
  set v := D.argumentGauge V
  set y := bc D.toDomSeq x
  set y' := bc D'.toDomSeq x
  set r₁ := D.relativeGauge V' (expMul (S.spacing 0 : ℂ) E V')
  set r₂ := D.relativeGauge V' (expMul (S.spacing 0 : ℂ) B V')
  have rearrange (vx vy' hy γy r₂y r₂y' gy' r₁y r₁y' r₁x : GLN) :
      vx⁻¹ * (hy * γy * (r₂y⁻¹ * (vy' * r₂y')) * gy'⁻¹ *
          ((r₁y⁻¹ * (vy' * r₁y'))⁻¹ * (r₁y⁻¹ * (vx * r₁x)))) =
        (vy'⁻¹ * vx)⁻¹ * (vy'⁻¹ * (hy * γy * r₂y⁻¹) * vy' * (r₂y' * gy'⁻¹ * r₁y'⁻¹)) *
          (vy'⁻¹ * vx) * r₁x := by
    group
  have hrot : D.argumentRotation V k x = ((v y')⁻¹ * v x)⁻¹ *
      ((v y')⁻¹ * (h y * γ y * (r₂ y)⁻¹) * v y' * (r₂ y' * (g y')⁻¹ * (r₁ y')⁻¹)) *
        ((v y')⁻¹ * v x) * r₁ x := by
    rw [argumentRotation, hk, H.eq_factors x hx, hu hW₂ hy', hu hW₁ hy', hu hW₁ hxp]
    exact rearrange (v x) (v y') (h y) (γ y) (r₂ y) (r₂ y') (g y') (r₁ y) (r₁ y') (r₁ x)
  set a := C₁ * m x with ha_def
  have hma : m x ≤ a := le_mul_of_one_le_left hm₀ hC₁
  have ha₀ : 0 ≤ a := hm₀.trans hma
  have ha : 1000 * a ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hmρ (by positivity : 0 ≤ 1000 * C₁)
    linarith
  have hq : ‖(((v y')⁻¹ * v x : GLN) : Mat)‖ * ‖((((v y')⁻¹ * v x)⁻¹ : GLN) : Mat)‖ ≤ 4 := by
    have h₁ := (hv y' hy').norm_mul_norm_inv_le_two le_rfl
    have h₂ := (hv x hxp).norm_mul_norm_inv_le_two le_rfl
    rw [mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
    calc _ ≤ ‖(((v y')⁻¹ : GLN) : Mat)‖ * ‖(v x : Mat)‖ *
          (‖(((v x)⁻¹ : GLN) : Mat)‖ * ‖(v y' : Mat)‖) := by
            gcongr <;> exact norm_mul_le _ _
      _ = (‖(v y' : Mat)‖ * ‖(((v y')⁻¹ : GLN) : Mat)‖) *
          (‖(v x : Mat)‖ * ‖(((v x)⁻¹ : GLN) : Mat)‖) := by ring
      _ ≤ 2 * 2 := by gcongr
      _ = 4 := by norm_num
  have h₁ : AnchorBound (h y * γ y * (r₂ y)⁻¹) (10 * a) :=
    ((((H.anchorBound_h x hx).mono hma).mul ((H.anchorBound_γ x hx).mono hma) (by linarith)
      (by linarith)).mul (hr₂ y hy).inv (by linarith) (by linarith)).mono (by linarith)
  have h₂ : AnchorBound (r₂ y' * (g y')⁻¹ * (r₁ y')⁻¹) (10 * a) :=
    (((hr₂ y' hy').mul ((H.anchorBound_g x hx).mono hma).inv (by linarith)
      (by linarith)).mul (hr₁ y' hy').inv (by linarith) (by linarith)).mono (by linarith)
  have h₃ := ((h₁.conj ((hv y' hy').norm_mul_norm_inv_le_two le_rfl)).mul h₂ (by linarith)
    (by linarith)).conj hq
  have h₄ := (h₃.mul (hr₁ x hxp) (by linarith) (by linarith)).mono
    (b := 1000 * C₁ * m x) (by linarith)
  rw [← hrot] at h₄
  exact ⟨h₄, h₄.adBound_three_mul (by linarith)⟩

omit [NeZero N] in
/-- The adjoint action of the identity. -/
private theorem norm_Ad_one_le (X : Mat) : ‖Ad (1 : GLN) X‖ ≤ 2 * ‖X‖ := by
  rw [Ad_one]
  linarith [norm_nonneg X]

/-- **The data without sources** (Core, `lem:argument-gauge`(iii)): at a gauge field in the axial
gauge of both sequences, with small plaquettes, all fields `0` and all transformations `1`, the
hypotheses `IsFrameNearArgument` hold with the bound `0`. -/
theorem isFrameNearArgument_of_axialOnBlock {G : GaugeGroup N} {S : Scales} {e e' : ℕ}
    {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R'] {D : DomainSeq S e he R}
    {D' : DomainSeq S e' he' R'} (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {Y : Finset (Site S.size)} {U : GField G S.size}
    (hP : ∀ x ∈ Y, ∀ q ∈ plaquettesIn (D.blockSites (D.blockPoint x)),
      (plaqDev U q : ℝ) ≤ ρ * (S.spacing 0 / S.spacing (D.blockPoint x).val.1) ^ 2)
    (hU : ∀ x ∈ Y, AxialOnBlock D.toSeqDom (D.blockPoint x) (U.toConfig.cast D.size_eq_N0))
    (hU' : ∀ x ∈ Y, AxialOnBlock D'.toSeqDom (D'.blockPoint x)
      (U.toConfig.cast D'.size_eq_N0)) :
    IsFrameNearArgument D D' ρ Y U 0 0 0 U.toConfig U.toConfig U.toConfig 1 1 1 1 0 where
  plaqDev_le := hP
  axialOnBlock := hU
  form_le _ _ _ _ := ⟨G.lie_subset_lieC G.zero_mem_lie, by simpa using hρ⟩
  argument_eq _ _ _ _ := by rw [expMul_zero_left]
  excess_le _ _ _ _ := by simp
  frame_eq _ _ _ _ := by rw [expMul_zero_left]
  boundary_le _ _ _ _ := by simp
  boundary_eq _ _ _ _ := by rw [expMul_zero_left]
  axialOnBlock_gauge x hx := by rw [Config.gauge_one]; exact hU' x hx
  norm_Ad_le _ _ _ _ X := norm_Ad_one_le X
  eq_factors x hx := by
    have hx' := mem_blockSites_blockPoint (D := D') x
    rw [argumentGauge_eq_one (hU x hx) ((blockSites_subset hΩ hx').2 (bc_mem_blockSites hx'))]
    simp
  anchorBound_h _ _ := anchorBound_one le_rfl
  anchorBound_γ _ _ := anchorBound_one le_rfl
  anchorBound_g _ _ := anchorBound_one le_rfl

end DomainSeq

/-! ### The rotation in a treated component -/

variable [NeZero N] {G : GaugeGroup N} {l : List (Matrix (Fin N) (Fin N) ℂ)ˣ} {ε : ℝ}

/-- **`‖Ad_t^{±1}‖ ≤ 1 + 4ⁿ ε` for a product `t` of `n` factors, each in `G` or within `ε ≤ 1` of
the identity with its inverse** (Core, the proof of `lem:component-rotation`).  In the Core the
factors are those of `t = e^{-iχλ} ṽ k₁⁻¹`, with `k₁ = e h₀ υ θ₁⁻¹ u'`, at the sites outside `𝒲₂`,
and those of `t = (w' w'' w̃)⁻¹` in `𝒲₂`. -/
theorem adBound_list_prod (hε₀ : 0 ≤ ε) (hε : ε ≤ 1)
    (hl : ∀ a ∈ l, a ∈ G.carrier ∨ AnchorBound a ε) : AdBound l.prod (1 + 4 ^ l.length * ε) := by
  suffices h : AdBound l.prod (1 + (4 ^ l.length - 1) * ε) from h.mono (by nlinarith)
  induction l with
  | nil => simpa using adBound_of_mem G.carrier.one_mem le_rfl
  | cons a l ih =>
    have ha : AdBound a (1 + 3 * ε) := (hl a List.mem_cons_self).elim
      (fun h ↦ adBound_of_mem h (by linarith)) fun h ↦ h.adBound_three_mul hε
    have h4 : (1 : ℝ) ≤ 4 ^ l.length := one_le_pow₀ (by norm_num)
    have h := mul_nonneg (sub_nonneg.2 h4) hε₀
    rw [List.prod_cons, List.length_cons, pow_succ]
    refine (ha.mul (by linarith) (by linarith)
      (ih fun b hb ↦ hl b (List.mem_cons_of_mem a hb))).mono ?_
    nlinarith [mul_le_mul_of_nonneg_left hε h]

/-- **The adjoint bound at one site** (Core, last step of `lem:component-rotation`). Let `t` be a
product of `n` factors, each in `G` or within `ε ≥ 0` of the identity together with its inverse.
If `4ⁿ ε ≤ (7/8) θ_i 2^{-(j-i)}`, then `t` satisfies `eq:rotation-bound` at index `1 ≤ i ≤ j`
for either margin. The application of `eq:component-rotation-room` takes `ε = C λ(x) E` and
uses index `1` on layer zero. Membership in `G^c` is a separate condition. -/
theorem adBound_list_prod_of_room {ρ : BoundaryRadii} {i j : ℕ} (hρ : ρ.IsValid j) (hi : 1 ≤ i)
    (hij : i ≤ j) (hε₀ : 0 ≤ ε) (hl : ∀ a ∈ l, a ∈ G.carrier ∨ AnchorBound a ε)
    (hroom : 4 ^ l.length * ε ≤ 7 / 8 * ρ.rotation i * 2⁻¹ ^ (j - i)) :
    AdBound l.prod (1 + ρ.margin * ρ.rotation i * 2⁻¹ ^ (j - i)) := by
  have hθ := hρ.rotation_mem i hi hij
  have hv : ρ.rotation i * 2⁻¹ ^ (j - i) ≤ 1 :=
    (mul_le_of_le_one_right hθ.1.le (pow_le_one₀ (by norm_num) (by norm_num))).trans hθ.2
  have hv₀ : 0 ≤ ρ.rotation i * 2⁻¹ ^ (j - i) := mul_nonneg hθ.1.le (by positivity)
  have hε : ε ≤ 4 ^ l.length * ε := le_mul_of_one_le_left hε₀ (one_le_pow₀ (by norm_num))
  have hm : (7 / 8 : ℝ) ≤ ρ.margin := by rcases hρ.margin_eq with h | h <;> rw [h]; norm_num
  rw [mul_assoc] at hroom ⊢
  refine (adBound_list_prod hε₀ (by linarith) hl).mono ?_
  linarith [mul_le_mul_of_nonneg_right hm hv₀]

end CoreLean.WilsonLoop
