module

public import CoreLean.NearDerivVI
public import CoreLean.WilsonLoop.Core.PairCurrentAnalytic
public import CoreLean.WilsonLoop.Core.PairFamilies
public import CoreLean.WilsonLoop.Core.SpacePairs

/-!
# The pairs of `W^Z_m(B'')` near a domain are roots of the first form — `lem:space-pairs`

The second part of Core `lem:space-pairs` (`Continuum Limit Drafts/BALABAN_CORE.tex`) applies the
lemma to the pair of the configuration `W^Z_m(B'')` on a domain `X̂ ⊂ Z^{∼-1}`, for a union `Z` of
cubes of `π_n`, `n ≥ m` (`prop:near-derivatives`): at the data `B''` of the polydisc of
`prop:near-derivatives`(iv),

  `‖B''‖_{∞, N_X̂} < 2c₂₀ min{α₀, α₁}`,  `‖B''‖_∞ < 2r_o`,

where `N_X̂` are the bonds of the layers with a first end within `½ M a_n` of `X̂`, the pair is a
root of the first form of the sets `𝔈°_m(X̂; ρ̄)` (`zoneRoots`), provided `eq:space-pairs-weighted`,

  `4c₂₀ min{α₀, α₁} ≤ ϱ⋆`,  `4e^{½δ₂} r_o e^{-¼δ₂M} ≤ ϱ⋆`.

The proof of the Core: the sequence of `W^Z_m(B'')` is the minimal sequence of `Z` of the order `m`;
its layer has the index `m` at the points within `a_m` of `X̂`, which lie in its top domain; for
such a point `y` a bond of `N_X̂` carries `‖B''‖ < 2c₂₀ min{α₀, α₁}`, and any other bond carries
`‖B''‖ < 2r_o` at a weighted distance of at least `½M - 1` from `y`, the weights of a sequence of
the order `m` being at least `a_m⁻¹`.  So `Σ_{B''}(y) ≤ ϱ⋆` (`eq:weighted-data`).

## Main statements

* `CoreLean.Lattices.SeqDom.dist_div_sp_le_wdist`: the weighted distance of a sequence whose
  domains above `m` are empty is at least the `ℓ^∞`-distance in the unit `a_m`;
  `CoreLean.Lattices.SeqDom.fst_le_of_mem_detSet`: its determining set has the indices `≤ m`.
* `CoreLean.WilsonLoop.weightedSup_le_max_of_nearBonds`: the weighted supremum at a point within
  `s` of `X` is at most `max{r₁, e^{-½δ(d - s)/a_m} r₂}` for data bounded by `r₁` on the bonds
  `N_X(d)` and by `r₂` everywhere.
* `CoreLean.WilsonLoop.le_fst_of_mem_Δy_zoneT`: the layer of the minimal sequence of `Z` of the
  order `m` has the index `m` at the points whose blocks contain a point of a set at the depth
  `½ M a_n` in `Z`.
* `CoreLean.WilsonLoop.zoneRoot_conditions_of_near`: the conditions of the roots of the first form
  (`zoneRoots`) on the polydisc of `prop:near-derivatives`(iv), under `eq:space-pairs-weighted`.
* `CoreLean.WilsonLoop.ofCurrent_zoneE_mem_scaledEvaluationPairs_of_near`: **`lem:space-pairs`**,
  second part: the pair of `W^Z_m(B'')` on `X̂`, at the data of the polydisc at which it is a
  representative of `𝔘^c_m(X̂; α₀, α₁)` with the real part `1`, is a pair of `𝔈°_m(X̂; θρ̄)`;
  `isHolomorphic_map_ofCurrent_zoneE`: these pairs form a holomorphic family as `B''` varies
  holomorphically.

## Implementation notes

* **The representative is a hypothesis**, as in the Core ("at every `B''` of the polydisc of its
  part (iv) for the domain `X̂` at which this pair is a representative of that space").
* **The numbers `c₂₀`, `α₀`, `α₁`** of `prop:near-derivatives` enter only through the polydisc and
  `eq:space-pairs-weighted`, and are arbitrary here; `r_o = C_d a^v_1/(4C'_d)` is read as
  upstream's `C_d · cubeEps / 4 = C_d a'^v_1/(4C'_d)`, with upstream's constant `a'^v_1` of its
  charts in the place of `a^v_1` (as for `zoneRoots`, deviation ledger #2273), and `δ₂` is the
  rate `δ` of upstream's derived constants.
* **The block of a point** of the determining set is the closed cube of side `a_i` around it
  (`Δy`), so the points `y` whose blocks contain a point of `X̂` are within `a_m/2` of `X̂`; the
  Core's bound "within `a_m`" is the weaker one.
* **The family.**  "As `B''` varies holomorphically these pairs form a family" is stated for the
  families of `def:pair-families` (`PolydiscFamily`, holomorphic through `PairOn.toAmbient`):
  `isHolomorphic_map_ofCurrent_zoneE`.  The class of the families of the constructions of
  `def:derived-terms`(i) is not formalised.

## References

* Core `lem:space-pairs`, `eq:space-pairs-weighted`, `prop:near-derivatives`(iv),
  `eq:weighted-data`, `def:minimal-sequence`, `def:distance`.
-/

@[expose] public section

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

/-! ### The weighted distance of a sequence of a bounded order -/

namespace Lattices.SeqDom

variable (S : SeqDom)

/-- **The weighted distance of a sequence whose domains above `m` are empty** is at least the
`ℓ^∞`-distance in the unit `a_m` (Core `def:distance`: the weights are at least `a_m⁻¹`;
upstream's `wdist_ge_scaled`). -/
theorem dist_div_sp_le_wdist {m : ℕ} (hm : S.Ω (m + 1) = ∅) (z z' : Tor (ellT S.L S.mT)) :
    dist z z' / sp S.L S.k m ≤ (wdist (S.toContSeq).D z z').toReal := by
  have hscale : ∀ z, (S.toContSeq).D.scale z ≤ m := fun z => by
    by_contra h
    have h1 := ((S.toContSeq).D.mem_scale z).1
    have h2 := (S.toContSeq).D.Ω_anti (show m + 1 ≤ (S.toContSeq).D.scale z by omega) h1
    rw [D_Ω, hm] at h2
    exact h2
  have h := wdist_ge_scaled (S.toContSeq).D m hscale z z'
  rw [D_a, ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ z z')] at h
  have hsp : 0 < sp S.L S.k m := sp_pos S.Lpos m
  calc dist z z' / sp S.L S.k m = (sp S.L S.k m)⁻¹ * ‖z - z'‖ := by
        rw [dist_eq_norm, div_eq_inv_mul]
    _ ≤ (sp S.L S.k m)⁻¹ * dist1 z z' :=
        mul_le_mul_of_nonneg_left (S.norm_le_dist1 z z') (inv_nonneg.2 hsp.le)
    _ ≤ _ := h

/-- **The points of the determining set of a sequence whose domains above `m` are empty have
the index of at most `m`.** -/
theorem fst_le_of_mem_detSet {m : ℕ} (hm : S.Ω (m + 1) = ∅) {q : ℕ × Tor (ellT S.L S.mT)}
    (hq : q ∈ S.detSet) : q.1 ≤ m := by
  by_contra h
  have := S.Ω_anti (show m + 1 ≤ q.1 by omega) hq.2.1.1
  rw [hm] at this
  exact this

end Lattices.SeqDom

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

open Lattices RetainedSmallField SequenceIndex

/-! ### The weighted supremum near a set -/

section WeightedSup

variable {E : Type*} [SeminormedAddCommGroup E] {T : SeqDom} {δ : ℝ} {B : LBond T → E}

/-- **The weighted supremum near a set** (Core, the proof of `lem:space-pairs`): for a sequence
whose domains above `m` are empty and a rate `δ ≥ 0`, at a point `y` within `s` of a point of `X`,
the weighted supremum `Σ_B(y)` (`eq:weighted-data`) of data bounded by `r₁ ≥ 0` on the bonds whose
first end is within `d` of `X` (`nearBonds`) and by `r₂` everywhere is at most
`max{r₁, e^{-½δ(d - s)/a_m} r₂}`: the other bonds have their first end at a distance of more than
`d - s` from `y`. -/
theorem weightedSup_le_max_of_nearBonds {m : ℕ} (hΩ : T.Ω (m + 1) = ∅) (hδ : 0 ≤ δ)
    {X : Set (Tor (ellT T.L T.mT))} {d s r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hN : ∀ c ∈ nearBonds T X d, ‖B c‖ ≤ r₁) (hF : ∀ c, ‖B c‖ ≤ r₂)
    {x y : Tor (ellT T.L T.mT)} (hx : x ∈ X) (hxy : dist x y ≤ s) :
    weightedSup T δ B y ≤ max r₁ (Real.exp (-(δ / 2) * ((d - s) / sp T.L T.k m)) * r₂) := by
  refine Real.iSup_le (fun c ↦ ?_) (le_max_of_le_left hr₁)
  by_cases hc : c ∈ nearBonds T X d
  · refine le_max_of_le_left ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hN c hc))
    exact Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) ENNReal.toReal_nonneg)
  refine le_max_of_le_right (mul_le_mul (Real.exp_le_exp.2 ?_) (hF c) (norm_nonneg _)
    (Real.exp_pos _).le)
  have hfar : d < dist c.1.2.1 x := by
    by_contra h
    exact hc ⟨x, hx, not_lt.1 h⟩
  have hsp : 0 < sp T.L T.k m := sp_pos T.Lpos m
  have hw := T.dist_div_sp_le_wdist hΩ y c.1.2.1
  have hy : d - s ≤ dist y c.1.2.1 := by
    have := dist_triangle c.1.2.1 y x
    rw [dist_comm c.1.2.1 y, dist_comm y x] at this
    linarith
  have hds : (d - s) / sp T.L T.k m ≤ (wdist T.toContSeq.D y c.1.2.1).toReal :=
    (div_le_div_of_nonneg_right hy hsp.le).trans hw
  nlinarith

end WeightedSup

/-! ### The layers of the minimal sequence near a deep set -/

section Zone

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S}
  {Z : Set (Tor (ellT S.L S.mT))} {m : ℕ} {hm : m ≤ S.k}

/-- **The layer near a deep set has the index `m`** (Core, the proof of `lem:space-pairs`: "its
layer has the index `m` at the points within `a_m` of `X̂`"; the proof of
`prop:near-derivatives`): for the minimal sequence of `Z` of the order `m ≤ n`, the points `y` of
the determining set whose blocks contain a point of a set `X` at the depth `½ M a_n` in `Z` have
the index `m`, for `M ≥ 2(27 + L) M_c` (a consequence of `def:block-size` for `L ≥ 9`,
`PairSetting.two_mul_mul_pow_mc_le`; the Core's assumption at l.8277).  They lie within `a_m/2`
of `X`, so at the depth of more than the depth `D_m` of the top domain (`minimalDomain_deep`,
`minDepth_bound`). -/
theorem le_fst_of_mem_Δy_zoneT (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {n : ℕ}
    (hmn : m ≤ n) {X : Set (Tor (ellT S.L S.mT))}
    (hfar : ∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w)
    {q : ℕ × Tor (ellT S.L S.mT)} (hq : q ∈ (zoneT S Q Z m hm).detSet)
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ X) (hzq : z ∈ (zoneT S Q Z m hm).Δy q) : m ≤ q.1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · exact Nat.zero_le _
  have hq1 := (zoneT S Q Z m hm).fst_le_of_mem_detSet (zone_Ω_succ S Q Z hm) hq
  have hzy : dist z q.2 ≤ sp S.L S.k q.1 / 2 := (zoneT S Q Z m hm).mem_Δ_dist hzq
  have ha := SequenceAverages.a0_pos S
  -- `a_{q.1} ≤ a_m ≤ M_c a_m`
  have hsp : sp S.L S.k q.1 ≤ gridSide S (S.L ^ Q.mc) m := by
    unfold gridSide
    refine (S.sp_mono hq1).trans (le_mul_of_one_le_left (sp_pos S.Lpos m).le ?_)
    exact_mod_cast Nat.one_le_pow _ _ S.Lpos
  have hbound := minDepth_bound S Q.m₁_le hM hm1 (show m ≤ (n - 1) + 1 by omega)
  obtain ⟨-, hG1, -⟩ := gridSide_facts S Q hM (hm1.trans_le hmn)
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hG0 : 0 ≤ gridSide S (S.L ^ S.mM) (n - 1) := (gridSide_pos S S.mM (n - 1)).le
  have h4 : 3 * gridSide S (S.L ^ S.mM) (n - 1) ≤ gridSide S (S.L ^ S.mM) n := by
    rw [hG1]; exact mul_le_mul_of_nonneg_right hL3 hG0
  have hc := gridSide_pos S Q.mc m
  have htop : q.2 ∈ RetainedSmallField.minimalDomain S Q.P.m₁ Q.mc Z m := by
    refine RetainedSmallField.minimalDomain_deep S Q.P.m₁ Q.mc Z m hm1 q.2 fun w hw ↦ ?_
    have h1 := hfar z hz w hw
    have h3 := dist_triangle z q.2 w
    have hzy' : dist z q.2 ≤ gridSide S (S.L ^ Q.mc) m / 2 := hzy.trans (by linarith)
    linarith
  by_contra hlt
  have hy : q.2 ∉ (zoneT S Q Z m hm).Ω (q.1 + 1) := hq.2.2
  refine hy ((zoneT S Q Z m hm).Ω_anti (show q.1 + 1 ≤ m by omega) ?_)
  change q.2 ∈ (if m ≤ m then RetainedSmallField.minimalDomain S Q.P.m₁ Q.mc Z m else ∅)
  simpa using htop

/-- **The weighted supremum at the points of the blocks near a set** (Core, the proof of
`lem:space-pairs`): for the minimal sequence of `Z` of the order `m ≤ n`, a rate `δ ≥ 0`, and data
bounded by `r₁ ≥ 0` on the bonds `N_X` with a first end within `½ M a_n` of `X` and by `r₂ ≥ 0`
everywhere, the weighted supremum at a point of the determining set whose block contains a point
of `X` is at most `max{r₁, e^{½δ} e^{-¼δM} r₂}`: the other bonds are at the weighted distance of
at least `½M - 1` from it. -/
theorem weightedSup_zoneT_le {E : Type*} [SeminormedAddCommGroup E] {δ : ℝ} (hδ : 0 ≤ δ) {n : ℕ}
    (hmn : m ≤ n) {X : Set (Tor (ellT S.L S.mT))} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    {B : LBond (zoneT S Q Z m hm) → E}
    (hN : ∀ c ∈ nearBonds (zoneT S Q Z m hm) X (gridSide S (S.L ^ S.mM) n / 2), ‖B c‖ ≤ r₁)
    (hF : ∀ c, ‖B c‖ ≤ r₂) {q : ℕ × Tor (ellT S.L S.mT)} (hq : q ∈ (zoneT S Q Z m hm).detSet)
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ X) (hzq : z ∈ (zoneT S Q Z m hm).Δy q) :
    weightedSup _ δ B q.2 ≤
      max r₁ (Real.exp (δ / 2) * Real.exp (-(δ / 4) * (S.L : ℝ) ^ S.mM) * r₂) := by
  have hspm := sp_pos (k := S.k) S.Lpos m
  have hzy : dist z q.2 ≤ sp S.L S.k m / 2 :=
    ((zoneT S Q Z m hm).mem_Δ_dist hzq).trans (by
      have := S.sp_mono ((zoneT S Q Z m hm).fst_le_of_mem_detSet (zone_Ω_succ S Q Z hm) hq)
      change sp S.L S.k q.1 / 2 ≤ _
      linarith)
  refine (weightedSup_le_max_of_nearBonds (zone_Ω_succ S Q Z hm) hδ hr₁ hN hF hz hzy).trans
    (max_le_max le_rfl (mul_le_mul_of_nonneg_right ?_ hr₂))
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  -- `(½ M a_n - ½ a_m)/a_m ≥ ½ M - ½`
  have hM : (S.L : ℝ) ^ S.mM * sp S.L S.k m ≤ gridSide S (S.L ^ S.mM) n := by
    unfold gridSide
    push_cast
    exact mul_le_mul_of_nonneg_left (S.sp_mono hmn) (by positivity)
  have hq : (S.L : ℝ) ^ S.mM / 2 - 1 ≤
      (gridSide S (S.L ^ S.mM) n / 2 - sp S.L S.k m / 2) / sp (zoneT S Q Z m hm).L
        (zoneT S Q Z m hm).k m := by
    change _ ≤ _ / sp S.L S.k m
    rw [le_div_iff₀ hspm]
    nlinarith
  nlinarith

end Zone

/-! ### The conditions of the roots of the first form near a domain -/

section NearRoots

variable [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {P : PairSpaceParams N C G}
  {Z : Set (Tor (ellT C.seqDom.L C.seqDom.mT))} {m n : ℕ} {hm : m ≤ C.seqDom.k}
  {X : Finset (Site C.size)}

/-- **The conditions of a root of the first form on the polydisc of `prop:near-derivatives`(iv)**
(Core, the proof of `lem:space-pairs`): for the minimal sequence of `Z` of the order `m ≤ n`, a
domain `X` whose points are at the depth `½ M a_n` in `Z`, with `M ≥ 2(27 + L) M_c`, and data
`B''` with `‖B''‖_{∞, N_X} < 2c₂₀ min{α₀, α₁}` and `‖B''‖_∞ < 2r_o`, `r_o = C_d ε/4`, which satisfy
`eq:space-pairs-weighted`, `4c₂₀ min{α₀, α₁} ≤ ϱ` and `4e^{½δ₂} r_o e^{-¼δ₂M} ≤ ϱ`: at every point
of the determining set whose block contains a site of `X` the layer has an index of at least `m`
and the weighted supremum of `B''` is at most `ϱ` (the conditions of `zoneRoots`, with `ϱ = ϱ⋆`).
-/
theorem zoneRoot_conditions_of_near
    (hM : 2 * (27 + C.seqDom.L) * C.seqDom.L ^ P.setting.pair.mc ≤ C.seqDom.L ^ C.seqDom.mM)
    (hmn : m ≤ n)
    (hfar : ∀ z ∈ C.toTorus X, ∀ w ∉ Z,
      gridSide C.seqDom (C.seqDom.L ^ C.seqDom.mM) n / 2 ≤ dist z w)
    {c₂₀ α₀ α₁ ϱ : ℝ} {B : LBond (zoneT C.seqDom P.setting.pair Z m hm) → Mat}
    (hN : ‖restrictBonds (nearBonds (zoneT C.seqDom P.setting.pair Z m hm) (C.toTorus X)
      (gridSide C.seqDom (C.seqDom.L ^ C.seqDom.mM) n / 2)) B‖ < 2 * c₂₀ * min α₀ α₁)
    (hB : ‖B‖ < 2 * (P.setting.consts.C_d * cubeEps C.seqDom P.setting.pair / 4))
    (hw₀ : 4 * c₂₀ * min α₀ α₁ ≤ ϱ)
    (hw₁ : 4 * Real.exp (P.setting.consts.δ / 2) *
      (P.setting.consts.C_d * cubeEps C.seqDom P.setting.pair / 4) *
        Real.exp (-(1 / 4) * P.setting.consts.δ * (C.seqDom.L : ℝ) ^ C.seqDom.mM) ≤ ϱ) :
    ∀ q ∈ (zoneT C.seqDom P.setting.pair Z m hm).detSet,
      (∃ x ∈ X, C.emb x ∈ (zoneT C.seqDom P.setting.pair Z m hm).Δy q) →
        m ≤ q.1 ∧ weightedSup _ P.setting.consts.δ B q.2 ≤ ϱ := by
  rintro q hq ⟨x, hx, hxq⟩
  have hxX : C.emb x ∈ C.toTorus X := Scales.emb_mem_toTorus.2 hx
  refine ⟨le_fst_of_mem_Δy_zoneT hM hmn hfar hq hxX hxq, ?_⟩
  have hr₁ : 0 ≤ 2 * c₂₀ * min α₀ α₁ := (norm_nonneg _).trans hN.le
  have hr₂ : 0 ≤ 2 * (P.setting.consts.C_d * cubeEps C.seqDom P.setting.pair / 4) :=
    (norm_nonneg _).trans hB.le
  have hδ := P.setting.consts.δ_pos.le
  refine (weightedSup_zoneT_le hδ hmn hr₁ hr₂ (fun c hc ↦ ?_)
    (fun c ↦ (norm_le_pi_norm B c).trans hB.le) hq hxX hxq).trans (max_le (by linarith) ?_)
  · have h := norm_le_pi_norm (restrictBonds (nearBonds (zoneT C.seqDom P.setting.pair Z m hm)
      (C.toTorus X) (gridSide C.seqDom (C.seqDom.L ^ C.seqDom.mM) n / 2)) B) c
    simp only [restrictBonds, hc, ↓reduceIte] at h
    exact h.trans hN.le
  · have he : -(P.setting.consts.δ / 4) * (C.seqDom.L : ℝ) ^ C.seqDom.mM =
        -(1 / 4) * P.setting.consts.δ * (C.seqDom.L : ℝ) ^ C.seqDom.mM := by ring
    rw [he]
    have h0 : 0 ≤ Real.exp (P.setting.consts.δ / 2) *
        Real.exp (-(1 / 4) * P.setting.consts.δ * (C.seqDom.L : ℝ) ^ C.seqDom.mM) := by positivity
    nlinarith

/-- **`lem:space-pairs`, second part: the pairs of `W^Z_m(B'')` near `X̂`** (Core): let `X̂` be an
admissible domain, interior at the scale `m ≤ k` for a decreasing label, with
`X̂ ⊂ Z^{∼-1}` for the cubes of `π_n`, `m ≤ n ≤ k`, and let `c` be a chart of the minimal sequence
of `Z` of the order `m`.  At the data `B''` with values in `𝔤^c` of the polydisc of
`prop:near-derivatives`(iv), `‖B''‖_{∞, N_X̂} < 2c₂₀ min{α₀, α₁}` and `‖B''‖_∞ < 2r_o`, under
`eq:space-pairs-weighted` with `ϱ⋆ = min{1/(2K_lr), ρ̄₁}`, the pair of `W^Z_m(B'')` on `X̂` is a
root of the first form; so where it is a representative of `𝔘^c_m(X̂; α₀, α₁)` with the real
part `1`, for `α₀ ≤ ρ_{0,m}/(2C_J)`, `α₁ ≤ ρ_{1,m}/2`, it is a pair of `𝔈°_m(X̂; θρ̄)`
(`ofCurrent_zoneE_mem_scaledEvaluationPairs`).  The block size is asked to satisfy
`M ≥ 2(27 + L) M_c`, a consequence of `def:block-size` for `L ≥ 9`
(`PairSetting.two_mul_mul_pow_mc_le`); the Core's assumption at l.8277. -/
theorem ofCurrent_zoneE_mem_scaledEvaluationPairs_of_near {Ω : ℕ → Finset (Site C.size)}
    {D : ℕ → Set (Finset (Site C.size))} {R : EvaluationRadii} {Klr : ℝ} {hKlr : 0 < Klr}
    {ρ₁ : ℝ} {base : (m : ℕ) → (X : Finset (Site C.size)) → Set (PairOn N X × SupportField G X)}
    {base_restrict : IsRestrictClosed base}
    {chain : (m' : ℕ) → (Y : Finset (Site C.size)) → Set (PairOn N Y × SupportField G Y)}
    (hM : 2 * (27 + C.seqDom.L) * C.seqDom.L ^ P.setting.pair.mc ≤ C.seqDom.L ^ C.seqDom.mM)
    (hnk : n ≤ C.seqDom.k) (hmn : m ≤ n)
    (hXZ : C.toTorus X ⊆
      tildeNeg C.seqDom (gridSide C.seqDom (C.seqDom.L ^ C.seqDom.mM) n) 1 Z)
    (hΩ : Antitone Ω) (hXD : X ∈ D m) (hX : IsInteriorDomain C Ω m X)
    (c : ZoneChart C.seqDom P.setting.pair Z m hm) {c₂₀ α₀ α₁ : ℝ}
    {B : LBond (zoneT C.seqDom P.setting.pair Z m hm) → Mat} (hBlie : ∀ b, B b ∈ G.lieC)
    (hN : ‖restrictBonds (nearBonds (zoneT C.seqDom P.setting.pair Z m hm) (C.toTorus X)
      (gridSide C.seqDom (C.seqDom.L ^ C.seqDom.mM) n / 2)) B‖ < 2 * c₂₀ * min α₀ α₁)
    (hB : ‖B‖ < 2 * (P.setting.consts.C_d * cubeEps C.seqDom P.setting.pair / 4))
    (hw₀ : 4 * c₂₀ * min α₀ α₁ ≤ starRadius Klr ρ₁)
    (hw₁ : 4 * Real.exp (P.setting.consts.δ / 2) *
      (P.setting.consts.C_d * cubeEps C.seqDom P.setting.pair / 4) *
        Real.exp (-(1 / 4) * P.setting.consts.δ * (C.seqDom.L : ℝ) ^ C.seqDom.mM) ≤
          starRadius Klr ρ₁)
    {A' : Form1 N C.size} (hα₀ : α₀ ≤ R.ρ₀ m / (2 * R.CJ)) (hα₁ : α₁ ≤ R.ρ₁ m / 2)
    (h : IsPairSpaceRep C G P.βd P.Br m α₀ α₁ α₀
      (PairOn.ofCurrent (C.spacing 0) P.setting.hG X ((zoneE c B).cast C.size_eq_N0.symm)) 1 A') :
    PairOn.ofCurrent (C.spacing 0) P.setting.hG X ((zoneE c B).cast C.size_eq_N0.symm) ∈
      scaledEvaluationPairs P Ω D R (EvaluationRoots.ofZone P Klr hKlr ρ₁ base base_restrict chain)
        m X := by
  have hfar := zone_far_half C.seqDom hnk hXZ
  have hZ : C.toTorus X ⊆ Z := fun z hz ↦ by
    by_contra hw
    have h1 := (hfar z hz z hw).trans_eq (dist_self _)
    linarith [gridSide_pos C.seqDom C.seqDom.mM n]
  have hε := P.setting.pair.C_d_mul_cubeEps_pos
  exact ofCurrent_zoneE_mem_scaledEvaluationPairs hΩ hXD hX hm c hZ hBlie (by linarith)
    (zoneRoot_conditions_of_near hM hmn hfar hN hB hw₀ hw₁) hα₀ hα₁ h

omit [NeZero N] in
/-- **The values of the cast of an analytic family of configurations are analytic.** -/
theorem Config.analyticAt_cast_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n n' : ℕ} (e : n = n') {U : E → Config N n} {p₀ : E}
    (h : ∀ μ x, AnalyticAt ℂ (fun p ↦ (U p μ x : Mat)) p₀) (μ : Fin 4) (x : Site n') :
    AnalyticAt ℂ (fun p ↦ ((U p).cast e μ x : Mat)) p₀ := by
  subst e
  exact h μ x

/-- **The pairs of `W^Z_m(B'')` form a family as `B''` varies holomorphically** (Core
`lem:space-pairs`, its last clause; `def:pair-families`): for a holomorphic family of data `B''(s)`
on a polydisc, with values in `𝔤^c` and in the polydisc of the chart, the pairs of
`e^{ia₀ℋ(B''(s))}` with their currents on `X` form a holomorphic family of pairs.  The field
`ℋ` of the chart is holomorphic on its polydisc (`thm:background-field`(iii)), the exponential is
entire, and the pair of a configuration with its current is holomorphic along holomorphic
families of configurations (`PairOn.analyticAt_toAmbient_ofCurrent`). -/
theorem isHolomorphic_map_ofCurrent_zoneE (c : ZoneChart C.seqDom P.setting.pair Z m hm)
    (X : Finset (Site C.size))
    (φ : PolydiscFamily (LBond (zoneT C.seqDom P.setting.pair Z m hm) → Mat))
    (hφ : φ.IsHolomorphic id)
    (hφB : ∀ s ∈ φ.domain, (∀ b, φ.toFun s b ∈ G.lieC) ∧
      ‖φ.toFun s‖ < P.setting.consts.C_d * cubeEps C.seqDom P.setting.pair) :
    (φ.map fun B ↦ PairOn.ofCurrent (C.spacing 0) P.setting.hG X
      ((zoneE c B).cast C.size_eq_N0.symm)).IsHolomorphic PairOn.toAmbient := by
  intro s hs
  obtain ⟨hlie, hn⟩ := hφB s hs
  have hH : AnalyticAt ℂ (zoneH c) (φ.toFun s) := (c.move.2.2 _ hn hlie).1
  have hE : ∀ μ x, AnalyticAt ℂ (fun B ↦ (zoneE c B μ x : Mat)) (φ.toFun s) := fun μ x ↦ by
    simp only [zoneE_eq_expMul]
    exact expMul_family_analyticAt _ (fun _ ↦ 1) (zoneH c) (fun _ _ ↦ analyticAt_const)
      (fun μ x ↦ analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hH μ) x) μ x
  have hU := Config.analyticAt_cast_apply C.size_eq_N0.symm hE
  have hg := PairOn.analyticAt_toAmbient_ofCurrent (C.spacing 0 : ℂ) P.setting.hG X hU
  have hd : DifferentiableAt ℂ φ.toFun s := hφ.differentiableAt (φ.isOpen_domain.mem_nhds hs)
  exact (hg.differentiableAt.comp s hd).differentiableWithinAt

end NearRoots

end WilsonLoop

end CoreLean
