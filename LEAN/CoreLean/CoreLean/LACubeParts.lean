module

public import CoreLean.LACubeTerms
public import CoreLean.LABoxGeom
public import CoreLean.LACubeCount

@[expose] public section

/-! # The parts of a cube constituent: the bounds of the single terms

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "*Fourth*, for a term of the sum
`⁽³⁾` the distance `d` of `eq:cube-box-term` is at least `Ma_{l−1}` (Lemma `lem:term-geometry`(iv)), so that it is at
most `(C_ct/𝗆)S_τh_jη_□e^{−δ₆(M/h_j − 3)}`".

`part3_term_bound`: a term `(j, X, z)` whose box `Z = Z^{(λ)}_X` lies in `□^{∼4}` with `j ≤ λ − 1 ≤ m` and whose domain is
at the distance at least `Ma_m` from the sites where `ζ ≠ 0`: the box is a union of cubes of `π_{λ−1}`
(`Zl_isCubeUnion`), `X` lies at the distance at least `Ma_{λ−1}/2` from its complement (`Zl_far`), and
`cube_terms_box_bound` with `d = Ma_m` gives the bound. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

/-- **The points of a domain `X ∈ 𝐃_j` lie at the distance at least `Ma_{λ−1}/2` from the complement of its box.** -/
theorem Zl_far' (S : SeqDom) {j l : ℕ} (hjl : j ≤ l - 1) (hlk : l - 1 ≤ S.k) {X : Set (Tor (ellT S.L S.mT))}
    (hX : IsLocDomain S j X) : ∀ z ∈ X, ∀ w ∉ Zl S l X, gridSide S (S.L ^ S.mM) (l - 1) / 2 ≤ dist z w := by
  intro z hz w hw
  by_contra hlt
  push Not at hlt
  rw [← stepSide_eq_gridSide] at hlt
  exact hw (Zl_far S hjl hlk hX hz hlt)

/-- **The bound of a term of the part `⁽³⁾`** (see the module documentation). -/
theorem part3_term_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ ∀ (D : CubeTermsData hG R₀ P₀ c₀),
    ∀ {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ D.m) {lv : ℕ} (hjlv : j ≤ lv - 1) (hlvm : lv - 1 ≤ D.m)
      {X : Set (Tor (ellT D.S.L D.S.mT))}, IsLocDomain D.S j X → Zl D.S lv X ⊆ cube4 D.S D.m D.k →
    ∀ (cZ : ZoneChart D.S D.Q (Zl D.S lv X) j (hjn.trans (Nat.le_of_succ_le D.hm))),
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := D.S) D.Q j α₀ α₁ E₀ κ), ∀ z ∈ D.S.TL j ∩ X,
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
      (∀ x, D.ζ x ≠ 0 → ∀ p ∈ X, stepSide D.S D.m ≤ dist (D.S.ef x) p) →
      ‖boxInt D.Q (Zl D.S lv X) (hjn.trans (Nat.le_of_succ_le D.hm)) (nearTerm cZ T.E X z) D.h
          (cubeAp D.S D.m D.k D.Θ D.H) (cubeFieldA D.S D.Θ D.ζ D.H)‖ ≤
        Cct / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize D.S j X)) * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) *
          D.η * Real.exp (-(P₀.δ / 2) * max 0 (stepSide D.S D.m / sp D.S.L D.S.k j - 3 / 2)) := by
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hB⟩ := cube_terms_box_bound G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, fun D j hj1 hjn lv hjlv hlvm X hX hZ4 cZ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a
    T z hz hC1 hC2 hd => ?_⟩
  have hlvk : lv - 1 ≤ D.S.k := hlvm.trans (Nat.le_of_succ_le D.hm)
  exact hB D hj1 hjn hjlv hlvm (Zl_isCubeUnion D.S lv X) hZ4 cZ hX (Zl_far' D.S hjlv hlvk hX) hα₀ hα₁ hα₀a hα₁a
    T z hz hC1 hC2 (stepSide D.S D.m) hd

/-- **The bounds of a term of the parts `⁽¹⁾` and `⁽²⁾`** for a term `(j, X, z)` with `X ⊂ □^{∼3}` (`cube_terms_iii`):
`|𝖼^{Z_τ}_τ − 𝗇_τ|` for its box `Z = Z^{(λ)}_X ⊂ □^{∼3}`, `j ≤ λ − 1 ≤ m`, and `|𝗇_τ|` at the distance `d₀`. -/
theorem part12_term_bounds (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (β cζ : ℝ) (hcζ : 0 ≤ cζ) :
    ∃ c₀ a Cct Cn Cd CM C₂₀ : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < Cn ∧ 0 < Cd ∧ 0 < CM ∧ 0 < C₂₀ ∧
    ∀ (D : CubeTermsData hG R₀ P₀ c₀), D.Q.βd = β → D.cζ = cζ →
    ∀ {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ D.m)
      (c' : ZoneChart D.S D.Q (cube0 D.S D.m D.k) j (hjn.trans (Nat.le_of_succ_le D.hm)))
      {X : Set (Tor (ellT D.S.L D.S.mT))}, IsLocDomain D.S j X → X ⊆ cube3 D.S D.m D.k →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := D.S) D.Q j α₀ α₁ E₀ κ), ∀ z ∈ D.S.TL j ∩ X,
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (D.S.L : ℝ) ^ D.S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (D.S.L : ℝ) ^ D.S.mM →
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
      -- the part `⁽²⁾`
      (∀ d₀ : ℝ, (∀ x, D.ζ x ≠ 0 → ∀ y ∈ X, d₀ ≤ dist (D.S.ef x) y) →
        ‖boxInt D.Q (cube0 D.S D.m D.k) (hjn.trans (Nat.le_of_succ_le D.hm)) (nearTerm c' T.E X z) D.h
            (cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H) (cubeFieldA D.S D.Θ D.ζ D.H)‖ ≤
          Cn / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize D.S j X)) * D.η *
            Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp D.S.L D.S.k j - 3 / 2))) ∧
      -- the part `⁽¹⁾`
      (∀ {lv : ℕ} (_ : j ≤ lv - 1) (_ : lv - 1 ≤ D.m), Zl D.S lv X ⊆ cube3 D.S D.m D.k →
        ∀ (cZ : ZoneChart D.S D.Q (Zl D.S lv X) j (hjn.trans (Nat.le_of_succ_le D.hm))),
        ‖boxInt D.Q (Zl D.S lv X) (hjn.trans (Nat.le_of_succ_le D.hm)) (nearTerm cZ T.E X z) D.h
            (cubeAp D.S D.m D.k D.Θ D.H) (cubeFieldA D.S D.Θ D.ζ D.H) -
          boxInt D.Q (cube0 D.S D.m D.k) (hjn.trans (Nat.le_of_succ_le D.hm)) (nearTerm c' T.E X z) D.h
            (cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H) (cubeFieldA D.S D.Θ D.ζ D.H)‖ ≤
          Cd * (1 + C₂₀ / min α₀ α₁) ^ 2 * (E₀ * Real.exp (-κ * linearSize D.S j X)) *
            Real.exp (-(P₀.δ / 2) * (gridSide D.S (D.S.L ^ D.S.mM) (lv - 1) / (8 * sp D.S.L D.S.k j))) * D.η) := by
  obtain ⟨c₀, a, Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hCct, hCn, hCd, hCM, hC₂₀, hB⟩ :=
    cube_terms_near_bounds G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  refine ⟨c₀, a, Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hCct, hCn, hCd, hCM, hC₂₀, fun D hβ hcD j hj1 hjn c' X hX hX3
    α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz hCM' hδM hC1 hC2 => ?_⟩
  obtain ⟨h1, h2⟩ := hB D hβ hcD hj1 hjn c' hX hX3 hα₀ hα₁ hα₀a hα₁a T z hz hCM' hδM hC1 hC2
  refine ⟨h1, @fun lv hjlv hlvm hZ3 cZ => ?_⟩
  have hlvk : lv - 1 ≤ D.S.k := hlvm.trans (Nat.le_of_succ_le D.hm)
  exact h2 hjlv hlvm (Zl_isCubeUnion D.S lv X) hZ3 cZ (Zl_far' D.S hjlv hlvk hX)

/-- **The points of `actSet S j z` lie at the distance at least `Ma_{λ−1}/2` from the complement of the box of the
action term `(j, z)`**, for `z` on the lattice of the scale `j`, `j ≤ λ − 1 ≤ k`, `M ≥ 6`: the centre `z` lies strictly
inside a cube of `π_{λ−1}` and the points of `actSet` within `3a_j ≤ Ma_{λ−1}/2` of it (`Zl_far_pt`). -/
theorem actSet_box_far (S : SeqDom) {j lv : ℕ} (hjlv : j ≤ lv - 1) (hlvk : lv - 1 ≤ S.k) (hM6 : 6 ≤ S.L ^ S.mM)
    {z : Site (SequenceAverages.N0 S)} (hz : Blocks.InLat S.L j z) :
    ∀ p ∈ actSet S j z, ∀ w ∉ Zl S lv (OldTerm.pair (S := S) j z).set,
      gridSide S (S.L ^ S.mM) (lv - 1) / 2 ≤ dist p w := by
  intro p hp w hw
  by_contra hlt
  push Not at hlt
  rw [← stepSide_eq_gridSide] at hlt
  apply hw
  have hjk : j ≤ S.k := hjlv.trans hlvk
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hss := stepSide_eq_pow_sp S (m := lv - 1) (j := j) hjlv
  -- `M a_{λ−1} ≥ 6a_j`
  have hs6 : 6 * sp S.L S.k j ≤ stepSide S (lv - 1) := by
    rw [hss]
    have h1 : (6 : ℝ) ≤ ((S.L ^ (S.mM + (lv - 1 - j)) : ℕ) : ℝ) := by
      have : S.L ^ S.mM ≤ S.L ^ (S.mM + (lv - 1 - j)) := Nat.pow_le_pow_right S.Lpos (by omega)
      exact_mod_cast hM6.trans this
    nlinarith
  -- the points of `actSet` are within `3a_j` of `z`
  have hpz : dist p (S.ef z) ≤ 3 * sp S.L S.k j := by
    rw [dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => (hp μ).trans ?_
    rw [WalkFamilies.sp_eq_a0 j]
    have ha := a0_pos S
    have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
    nlinarith
  have hzX : S.ef z ∈ (OldTerm.pair (S := S) j z).set := by
    show S.ef z ∈ cell (2 * sp S.L S.k j) (S.ef z)
    rw [mem_cell, sub_self, norm_zero]; positivity
  have hodd : Odd (S.L ^ (S.mM + (lv - 1 - j))) := S.L_odd.pow
  have hM' : 0 < 2 * S.L ^ (S.mT + (S.k - j)) := by have := S.Lpos; positivity
  exact Zl_far_pt S hlvk hzX hspj hM' (ellT_eq S.Lpos hjk) hodd hss (S.ef_mem_TL_of hz) hpz
    (by linarith) hlt

/-- **The bound of an action term of the part `⁽³⁾`**: an action term `(j, z)` whose box `Z^{(λ)}_{X_τ}` lies in
`□^{∼4}`, `j ≤ λ − 1 ≤ m`, with `actSet S j z` at the distance at least `d` from the sites where `ζ ≠ 0`. -/
theorem part3_action_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a c₁₅ Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < c₁₅ ∧ 0 < Cct ∧ ∀ (D : CubeTermsData hG R₀ P₀ c₀),
    ∀ {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ D.m) {lv : ℕ} (hjlv : j ≤ lv - 1) (hlvm : lv - 1 ≤ D.m)
      {z : Site (SequenceAverages.N0 D.S)}, Blocks.InLat D.S.L j z →
      Zl D.S lv (OldTerm.pair (S := D.S) j z).set ⊆ cube4 D.S D.m D.k →
    ∀ (cZ : ZoneChart D.S D.Q (Zl D.S lv (OldTerm.pair (S := D.S) j z).set) j
      (hjn.trans (Nat.le_of_succ_le D.hm))),
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
    ∀ d : ℝ, (∀ x, D.ζ x ≠ 0 → ∀ p ∈ actSet D.S j z, d ≤ dist (D.S.ef x) p) →
      ‖boxInt D.Q (Zl D.S lv (OldTerm.pair (S := D.S) j z).set) (hjn.trans (Nat.le_of_succ_le D.hm))
          (fun B => actionW (hBase D.S.L j z) (zoneE cZ (dataL hG _ B))) D.h
          (cubeAp D.S D.m D.k D.Θ D.H) (cubeFieldA D.S D.Θ D.ζ D.H)‖ ≤
        Cct / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * D.η *
          Real.exp (-(P₀.δ / 2) * max 0 (d / sp D.S.L D.S.k j - 3 / 2)) := by
  obtain ⟨c₀, a, c₁₅, Cct, hc₀, ha, hc₁₅, hCct, hB⟩ := cube_terms_box_bound_action G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, c₁₅, Cct, hc₀, ha, hc₁₅, hCct, fun D j hj1 hjn lv hjlv hlvm z hz hZ4 cZ α₀ α₁ hα₀ hα₁ hα₀a hα₁a
    hC1 hC2 d hd => ?_⟩
  have hlvk : lv - 1 ≤ D.S.k := hlvm.trans (Nat.le_of_succ_le D.hm)
  exact hB D hj1 hjn hjlv hlvm (Zl_isCubeUnion D.S lv _) hZ4 cZ z (actSet_box_far D.S hjlv hlvk D.hM6 hz)
    hα₀ hα₁ hα₀a hα₁a hC1 hC2 d hd

/-- **The bounds of an action term of the parts `⁽¹⁾` and `⁽²⁾`** (`cube_terms_iii_action`), for an action term
`(j, z)` with `actSet S j z ⊂ □^{∼3}`. -/
theorem part12_action_bounds (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (β cζ : ℝ) (hcζ : 0 ≤ cζ) :
    ∃ c₀ a c₁₅ c₁₅' Cct Cn Cd CM C₂₀ : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < c₁₅ ∧ 0 < c₁₅' ∧ 0 < Cct ∧ 0 < Cn ∧ 0 < Cd ∧
      0 < CM ∧ 0 < C₂₀ ∧
    ∀ (D : CubeTermsData hG R₀ P₀ c₀), D.Q.βd = β → D.cζ = cζ →
    ∀ {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ D.m)
      (c' : ZoneChart D.S D.Q (cube0 D.S D.m D.k) j (hjn.trans (Nat.le_of_succ_le D.hm)))
      {z : Site (SequenceAverages.N0 D.S)}, Blocks.InLat D.S.L j z → actSet D.S j z ⊆ cube3 D.S D.m D.k →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (D.S.L : ℝ) ^ D.S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (D.S.L : ℝ) ^ D.S.mM →
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
      (∀ d₀ : ℝ, (∀ x, D.ζ x ≠ 0 → ∀ y ∈ actSet D.S j z, d₀ ≤ dist (D.S.ef x) y) →
        ‖boxInt D.Q (cube0 D.S D.m D.k) (hjn.trans (Nat.le_of_succ_le D.hm))
            (fun B => actionW (hBase D.S.L j z) (zoneE c' (dataL hG _ B))) D.h
            (cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H) (cubeFieldA D.S D.Θ D.ζ D.H)‖ ≤
          Cn / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * D.η *
            Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp D.S.L D.S.k j - 3 / 2))) ∧
      (∀ {lv : ℕ} (_ : j ≤ lv - 1) (_ : lv - 1 ≤ D.m),
        Zl D.S lv (OldTerm.pair (S := D.S) j z).set ⊆ cube3 D.S D.m D.k →
        ∀ (cZ : ZoneChart D.S D.Q (Zl D.S lv (OldTerm.pair (S := D.S) j z).set) j
          (hjn.trans (Nat.le_of_succ_le D.hm))),
        ‖boxInt D.Q (Zl D.S lv (OldTerm.pair (S := D.S) j z).set) (hjn.trans (Nat.le_of_succ_le D.hm))
            (fun B => actionW (hBase D.S.L j z) (zoneE cZ (dataL hG _ B))) D.h
            (cubeAp D.S D.m D.k D.Θ D.H) (cubeFieldA D.S D.Θ D.ζ D.H) -
          boxInt D.Q (cube0 D.S D.m D.k) (hjn.trans (Nat.le_of_succ_le D.hm))
            (fun B => actionW (hBase D.S.L j z) (zoneE c' (dataL hG _ B))) D.h
            (cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H) (cubeFieldA D.S D.Θ D.ζ D.H)‖ ≤
          Cd * (1 + C₂₀ / min α₀ α₁) ^ 2 * (1600 * (c₁₅' * min α₀ α₁) ^ 2) *
            Real.exp (-(P₀.δ / 2) * (gridSide D.S (D.S.L ^ D.S.mM) (lv - 1) / (8 * sp D.S.L D.S.k j))) * D.η) := by
  obtain ⟨c₀, a, c₁₅, c₁₅', Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hc₁₅, hc₁₅', hCct, hCn, hCd, hCM, hC₂₀, hB⟩ :=
    cube_terms_near_bounds_action G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  refine ⟨c₀, a, c₁₅, c₁₅', Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hc₁₅, hc₁₅', hCct, hCn, hCd, hCM, hC₂₀,
    fun D hβ hcD j hj1 hjn c' z hz hz3 α₀ α₁ hα₀ hα₁ hα₀a hα₁a hCM' hδM hC1 hC2 => ?_⟩
  obtain ⟨h1, h2⟩ := hB D hβ hcD hj1 hjn c' z hz3 hα₀ hα₁ hα₀a hα₁a hCM' hδM hC1 hC2
  refine ⟨h1, @fun lv hjlv hlvm hZ3 cZ => ?_⟩
  have hlvk : lv - 1 ≤ D.S.k := hlvm.trans (Nat.le_of_succ_le D.hm)
  exact h2 hjlv hlvm (Zl_isCubeUnion D.S lv _) hZ3 cZ (actSet_box_far D.S hjlv hlvk D.hM6 hz)

end RetainedSmallField
end CoreLean
