module

public import CoreLean.LACubeParts
public import CoreLean.LACubeScale

@[expose] public section

/-! # A cube constituent at one scale: the terms of the part `⁽²⁾`

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "*Third*, let
`τ ∈ 𝒩(□, j)` not be a term of `eq:cube-constituent`; its level `λ` is at least `l − 1 ≥ j + N_t`
(Lemma `term-geometry`(iii)). If `τ` is treated by its box, `ζ_□` vanishes at the sites of `Z_τ`, and the sites outside
`Z_τ` are at an `ℓ^∞`-distance of at least `Ma_{λ−1} ≥ Ma_{l−2}` from `X_τ ⊂ Z_τ^{∼−1}`; so the distance `d₀` of
`eq:cube-near-term` is at least `Ma_{l−2}` […]. If `τ` is treated directly, then either `λ ≤ j + N_t`, so that
`j = l − 1 − N_t`, or `τ` is a term `(j, X, z)` with `d_j(X) ≥ ½L^{l−2−j} − 2` (Lemma `term-geometry`(vi)), and
`|𝗇_τ| ≤ (C_ct/𝗆)S_𝖥η_□`."

Here `m = l − 1` is the scale of the cube. The terms of `𝒩(□, j)` are terms of `𝒯` (`term_geometry_ii`), and their
level is at least `m` (`term_geometry_iii`). The sites outside the box `Z^{(λ)}_X` are at the distance at least
`Ma_{λ−1}/2` from `X` (`Zl_far`, `Zl_far_pt`); this is the distance used here, the core's `Ma_{λ−1}` being the
distance from `X ⊂ Z^{∼−1}` to the complement of `Z`, not to its sites. For the action terms the set `X'_z` of the
plaquettes lies within `3a_j` of `z`.
* `part2_triple_box`, `part2_pair_box`: the terms treated by their box, with `d₀ = Ma_{m−1}/2` and
  `d₀ = Ma_{m−1}/2 − 3a_j`.
* `part2_triple_direct`, `part2_pair_direct`: the terms treated directly; for a triple `m ≤ j + N_t` or
  `d_j(X) ≥ ½L^{m−1−j} − 2`, for an action term `m ≤ j + N_t`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

/-- `a ↦ Ma_a` is increasing. -/
theorem stepSide_le_of_le (S : SeqDom) {a b : ℕ} (h : a ≤ b) : stepSide S a ≤ stepSide S b := by
  have e := stepSide_add (S := S) a (b - a)
  rw [show a + (b - a) = b by omega] at e
  rw [e]
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (b - a) := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hs := stepSide_pos S a
  nlinarith

theorem linearSize_nonneg' (S : SeqDom) (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) : 0 ≤ linearSize S j X := by
  unfold linearSize
  split_ifs
  · exact (scaleGrid S j).d_nonneg _ _
  · exact le_rfl

open Classical in
/-- A term of `𝒩(□, j)` is a term of `𝒯`, and its level is at least `m`. -/
theorem nearTerm_mem {S : SeqDom} {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (OD : OldTermData S n)
    {m : ℕ} (hmn : m < n + 1) {k : Fin 4 → Fin (stepQ S m)} (hgood : IsGood S m k) {j : ℕ} (hj1 : 1 ≤ j)
    (hjm : j ≤ m) (hjk : j ≤ S.k) {τ : OldTerm S} (hτ : τ ∈ nearTerms hjk m k)
    (hX2 : τ.set ⊆ cube2 S m k) : τ.Mem OD ∧ m ≤ level S n τ.set := by
  have hlev := (term_geometry_iii hn hR ⟨m, hmn⟩ ⟨k, hgood⟩ hX2).1
  refine ⟨?_, hlev⟩
  obtain ⟨ht, hp⟩ := term_geometry_ii (by omega) OD m (by omega) k hgood hj1 hjm
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hτ
  rcases i with ⟨p, hp'⟩ | ⟨z, hz⟩
  · obtain ⟨⟨hXl, -⟩, hzT, hzX⟩ := (mem_nfPairs S hjk m k p).1 hp'
    exact ht p.1 p.2 hXl hX2 hzT hzX
  · exact (hp z (Finset.mem_filter.1 hz).2.1 hX2).1

variable {N : ℕ} [NeZero N]

open Classical in
/-- **A term of the part `⁽²⁾` treated by its box**. -/
theorem part2_triple_box (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (β cζ : ℝ) (hcζ : 0 ≤ cζ) :
    ∃ c₀ a Cct Cn Cd CM C₂₀ : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < Cn ∧ 0 < Cd ∧ 0 < CM ∧ 0 < C₂₀ ∧
    ∀ (D : CubeTermsData hG R₀ P₀ c₀), D.Q.βd = β → D.cζ = cζ →
    ∀ {n : ℕ} (hn : n + 1 ≤ D.S.k), 27 ≤ D.S.R →
    ∀ (OD : OldTermData D.S n) (hDm : D.m < n + 1) (hgood : IsGood D.S D.m D.k),
      D.ζ = zetaSite (S := D.S) (n := n) (some ⟨⟨D.m, hDm⟩, ⟨D.k, hgood⟩⟩) →
    ∀ (E : ℕ → TermFamily (N := N) D.S) (βw : ℕ → ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ D.m)
      (c₀' : ZoneChart D.S D.Q (cube0 D.S D.m D.k) j (hjm.trans (Nat.le_of_succ_le D.hm)))
      {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := D.S) D.Q j α₀ α₁ E₀ κ), E j = T.E →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (D.S.L : ℝ) ^ D.S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (D.S.L : ℝ) ^ D.S.mM →
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
    ∀ {X : Set (Tor (ellT D.S.L D.S.mT))} {z : Tor (ellT D.S.L D.S.mT)},
      OldTerm.triple j X z ∈ nearTerms (hjm.trans (Nat.le_of_succ_le D.hm)) D.m D.k →
      ¬ InKCube OD ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ (.triple j X z) → TreatedByBox D.S OD (.triple j X z) →
      IsLocDomain D.S j X ∧ z ∈ X ∧ z ∈ D.S.TL j ∧ X ⊆ cube2 D.S D.m D.k ∧
      ‖termWeight βw (.triple j X z) *
          nearValue D.Q D.m D.k (hjm.trans (Nat.le_of_succ_le D.hm)) c₀' (E j) D.h D.Θ D.ζ D.H
            (.triple j X z)‖ ≤
        Cn / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize D.S j X)) * D.η *
          Real.exp (-(P₀.δ / 2) * max 0 (stepSide D.S (D.m - 1) / 2 / sp D.S.L D.S.k j - 3 / 2)) := by
  obtain ⟨c₀, a, Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hCct, hCn, hCd, hCM, hC₂₀, hB⟩ :=
    part12_term_bounds G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  refine ⟨c₀, a, Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hCct, hCn, hCd, hCM, hC₂₀, fun D hβ hcD n hn hR OD hDm
    hgood hDζ E βw j hj1 hjm c₀' α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET hCM' hδM hC1 hC2 X z hNt hNA hTB => ?_⟩
  classical
  have hmk : D.m ≤ D.S.k := Nat.le_of_succ_le D.hm
  have hjk : j ≤ D.S.k := hjm.trans hmk
  obtain ⟨-, hp⟩ := mem_nearTerms_triple hjk D.m D.k hNt
  obtain ⟨⟨hXl, hX2⟩, hzT, hzX⟩ := (mem_nfPairs D.S hjk D.m D.k (X, z)).1 hp
  refine ⟨hXl, hzX, hzT, hX2, ?_⟩
  obtain ⟨hMem, hlv0⟩ := nearTerm_mem hn hR OD hDm hgood hj1 hjm hjk hNt hX2
  set lv := level D.S n X with hlvdef
  have hlv0' : D.m ≤ lv := hlv0
  have hlvn : lv ≤ n + 1 := (level_spec n X).1
  have h1 : j + 1 + OD.Nt ≤ lv := hTB.1
  have hjlv : j ≤ lv - 1 := by omega
  have hlvk : lv - 1 ≤ D.S.k := by omega
  have hX3 : X ⊆ cube3 D.S D.m D.k := fun w hw => by
    have := (mem_tilde_iff (S := D.S) hmk D.k 2).1 (hX2 hw)
    refine (mem_tilde_iff (S := D.S) hmk D.k 3).2 ?_
    have hs := stepSide_pos D.S D.m
    push_cast at this ⊢
    linarith
  -- the sites where `ζ_□ ≠ 0` lie outside the box, at the distance at least `Ma_{m−1}/2` from `X`
  have hd : ∀ x, D.ζ x ≠ 0 → ∀ y ∈ X, stepSide D.S (D.m - 1) / 2 ≤ dist (D.S.ef x) y := by
    intro x hx y hy
    by_contra hlt
    push Not at hlt
    have hmono := stepSide_le_of_le D.S (show D.m - 1 ≤ lv - 1 by omega)
    have hw : D.S.ef x ∈ Zl D.S lv X :=
      Zl_far D.S hjlv hlvk hXl hy (by rw [dist_comm]; linarith)
    exact hNA ⟨hMem, hTB, hjk, x, hw, by rw [← hDζ]; exact hx⟩
  have hb := (hB D hβ hcD hj1 hjm c₀' hXl hX3 hα₀ hα₁ hα₀a hα₁a T z ⟨hzT, hzX⟩ hCM' hδM hC1 hC2).1 _ hd
  have hnv : nearValue D.Q D.m D.k hjk c₀' (E j) D.h D.Θ D.ζ D.H (.triple j X z) =
      boxInt D.Q (cube0 D.S D.m D.k) hjk (nearTerm c₀' T.E X z) D.h
        (cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H) (cubeFieldA D.S D.Θ D.ζ D.H) := by
    simp only [nearValue, hET]
  rw [hnv, termWeight, one_mul]
  exact hb

open Classical in
/-- **An action term of the part `⁽²⁾` treated by its box**. -/
theorem part2_pair_box (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (β cζ : ℝ) (hcζ : 0 ≤ cζ) :
    ∃ c₀ a c₁₅ c₁₅' Cct Cn Cd CM C₂₀ : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < c₁₅ ∧ 0 < c₁₅' ∧ 0 < Cct ∧ 0 < Cn ∧ 0 < Cd ∧
      0 < CM ∧ 0 < C₂₀ ∧
    ∀ (D : CubeTermsData hG R₀ P₀ c₀), D.Q.βd = β → D.cζ = cζ →
    ∀ {n : ℕ} (hn : n + 1 ≤ D.S.k), 27 ≤ D.S.R →
    ∀ (OD : OldTermData D.S n) (hDm : D.m < n + 1) (hgood : IsGood D.S D.m D.k),
      D.ζ = zetaSite (S := D.S) (n := n) (some ⟨⟨D.m, hDm⟩, ⟨D.k, hgood⟩⟩) →
    ∀ (E : ℕ → TermFamily (N := N) D.S) (βw : ℕ → ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ D.m)
      (c₀' : ZoneChart D.S D.Q (cube0 D.S D.m D.k) j (hjm.trans (Nat.le_of_succ_le D.hm)))
      {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      3 * stepSide D.S D.m + sp D.S.L D.S.k j ≤ ellT D.S.L D.S.mT / 2 →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (D.S.L : ℝ) ^ D.S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (D.S.L : ℝ) ^ D.S.mM →
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
    ∀ {z : Site (SequenceAverages.N0 D.S)},
      OldTerm.pair j z ∈ nearTerms (hjm.trans (Nat.le_of_succ_le D.hm)) D.m D.k →
      ¬ InKCube OD ⟨D.m, hDm⟩ ⟨D.k, hgood⟩ (.pair j z) → TreatedByBox D.S OD (.pair j z) →
      z ∈ cube4Sites D.S j D.m D.k ∧
      ‖termWeight βw (.pair j z) *
          nearValue D.Q D.m D.k (hjm.trans (Nat.le_of_succ_le D.hm)) c₀' (E j) D.h D.Θ D.ζ D.H (.pair j z)‖ ≤
        |βw j| * (Cn / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * D.η *
          Real.exp (-(P₀.δ / 2) * max 0 ((stepSide D.S (D.m - 1) / 2 - 3 * sp D.S.L D.S.k j) /
            sp D.S.L D.S.k j - 3 / 2))) := by
  obtain ⟨c₀, a, c₁₅, c₁₅', Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hc₁₅, hc₁₅', hCct, hCn, hCd, hCM, hC₂₀, hB⟩ :=
    part12_action_bounds G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  refine ⟨c₀, a, c₁₅, c₁₅', Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hc₁₅, hc₁₅', hCct, hCn, hCd, hCM, hC₂₀,
    fun D hβ hcD n hn hR OD hDm hgood hDζ E βw j hj1 hjm c₀' α₀ α₁ hα₀ hα₁ hα₀a hα₁a hsmall hCM' hδM hC1 hC2 z
      hNt hNA hTB => ?_⟩
  classical
  have hmk : D.m ≤ D.S.k := Nat.le_of_succ_le D.hm
  have hjk : j ≤ D.S.k := hjm.trans hmk
  obtain ⟨-, hzB⟩ := mem_nearTerms_pair hjk D.m D.k hNt
  have hX2 : (OldTerm.pair (S := D.S) j z).set ⊆ cube2 D.S D.m D.k :=
    pairSet_sub_cube2 D.S hmk hj1 hjm D.k hsmall hzB
  have hlat : Blocks.InLat D.S.L j z := (Finset.mem_filter.1 hzB).2.1
  have hspj := Lattices.sp_pos (k := D.S.k) D.S.Lpos j
  have hzX : D.S.ef z ∈ (OldTerm.pair (S := D.S) j z).set := by
    show D.S.ef z ∈ cell (2 * sp D.S.L D.S.k j) (D.S.ef z)
    rw [mem_cell, sub_self, norm_zero]; positivity
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlat, ?_⟩, ?_⟩
  · have h2 := hX2 hzX
    have := (mem_tilde_iff (S := D.S) hmk D.k 2).1 h2
    refine (mem_tilde_iff (S := D.S) hmk D.k 4).2 ?_
    have hs := stepSide_pos D.S D.m
    push_cast at this ⊢
    linarith
  obtain ⟨hMem, hlv0⟩ := nearTerm_mem hn hR OD hDm hgood hj1 hjm hjk hNt hX2
  set lv := level D.S n (OldTerm.pair (S := D.S) j z).set with hlvdef
  have hlv0' : D.m ≤ lv := hlv0
  have hlvn : lv ≤ n + 1 := (level_spec n _).1
  have h1 : j + 1 + OD.Nt ≤ lv := hTB.1
  have hjlv : j ≤ lv - 1 := by omega
  have hlvk : lv - 1 ≤ D.S.k := by omega
  have hM' : 0 < 2 * D.S.L ^ (D.S.mT + (D.S.k - j)) := by have := D.S.Lpos; positivity
  -- the sites where `ζ_□ ≠ 0` are at the distance at least `Ma_{m−1}/2` from `z`, and `X'_z` within `3a_j` of `z`
  have hd : ∀ x, D.ζ x ≠ 0 → ∀ y ∈ actSet D.S j z,
      stepSide D.S (D.m - 1) / 2 - 3 * sp D.S.L D.S.k j ≤ dist (D.S.ef x) y := by
    intro x hx y hy
    have hfar : stepSide D.S (D.m - 1) / 2 ≤ dist (D.S.ef z) (D.S.ef x) := by
      by_contra hlt
      push Not at hlt
      have hmono := stepSide_le_of_le D.S (show D.m - 1 ≤ lv - 1 by omega)
      have hw : D.S.ef x ∈ Zl D.S lv (OldTerm.pair (S := D.S) j z).set :=
        Zl_far_pt D.S hlvk hzX hspj hM' (ellT_eq D.S.Lpos hjk) (D.S.L_odd.pow (n := D.S.mM + (lv - 1 - j)))
          (stepSide_eq_pow_sp D.S hjlv) (D.S.ef_mem_TL_of hlat) (le_of_eq (dist_self _))
          (half_pos (stepSide_pos D.S (lv - 1))).le (by linarith)
      exact hNA ⟨hMem, hTB, hjk, x, hw, by rw [← hDζ]; exact hx⟩
    have hyz : dist y (D.S.ef z) ≤ 3 * sp D.S.L D.S.k j := by
      rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ => (hy μ).trans ?_
      rw [WalkFamilies.sp_eq_a0 j]
      have ha := a0_pos D.S
      have hL1 : (1 : ℝ) ≤ (D.S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast D.S.Lpos)
      nlinarith
    have := dist_triangle (D.S.ef z) (D.S.ef x) y
    have := dist_triangle (D.S.ef z) y (D.S.ef x)
    rw [dist_comm (D.S.ef z) y] at this
    rw [dist_comm y (D.S.ef x)] at this
    linarith
  have hact : actSet D.S j z ⊆ cube3 D.S D.m D.k := actSet_sub_cube3 D.S D.Q D.hM D.hm D.k hjm hzB
  have hb := (hB D hβ hcD hj1 hjm c₀' hlat hact hα₀ hα₁ hα₀a hα₁a hCM' hδM hC1 hC2).1 _ hd
  have hnv : nearValue D.Q D.m D.k hjk c₀' (E j) D.h D.Θ D.ζ D.H (.pair j z) =
      boxInt D.Q (cube0 D.S D.m D.k) hjk (fun B => actionW (hBase D.S.L j z) (zoneE c₀' (dataL hG _ B))) D.h
        (cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H) (cubeFieldA D.S D.Θ D.ζ D.H) := rfl
  rw [hnv, termWeight, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

open Classical in
/-- **A term of the part `⁽²⁾` treated directly**: `m ≤ j + N_t` or `d_j(X) ≥ ½L^{m−1−j} − 2`
(`term_geometry_vi`), and `|𝗇_τ|` at the distance `0`. -/
theorem part2_triple_direct (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (β cζ : ℝ) (hcζ : 0 ≤ cζ) :
    ∃ c₀ a Cct Cn Cd CM C₂₀ : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < Cn ∧ 0 < Cd ∧ 0 < CM ∧ 0 < C₂₀ ∧
    ∀ (D : CubeTermsData hG R₀ P₀ c₀), D.Q.βd = β → D.cζ = cζ →
    ∀ {n : ℕ} (hn : n + 1 ≤ D.S.k), 27 ≤ D.S.R →
    ∀ (OD : OldTermData D.S n) (hDm : D.m < n + 1) (hgood : IsGood D.S D.m D.k)
      (E : ℕ → TermFamily (N := N) D.S) (βw : ℕ → ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ D.m)
      (c₀' : ZoneChart D.S D.Q (cube0 D.S D.m D.k) j (hjm.trans (Nat.le_of_succ_le D.hm)))
      {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := D.S) D.Q j α₀ α₁ E₀ κ), E j = T.E →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (D.S.L : ℝ) ^ D.S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (D.S.L : ℝ) ^ D.S.mM →
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
    ∀ {X : Set (Tor (ellT D.S.L D.S.mT))} {z : Tor (ellT D.S.L D.S.mT)},
      OldTerm.triple j X z ∈ nearTerms (hjm.trans (Nat.le_of_succ_le D.hm)) D.m D.k →
      ¬ TreatedByBox D.S OD (.triple j X z) →
      IsLocDomain D.S j X ∧ z ∈ X ∧ z ∈ D.S.TL j ∧ X ⊆ cube2 D.S D.m D.k ∧
      (D.m ≤ j + OD.Nt ∨ 1 / 2 * (D.S.L : ℝ) ^ (D.m - 1 - j) - 2 ≤ linearSize D.S j X) ∧
      ‖termWeight βw (.triple j X z) *
          nearValue D.Q D.m D.k (hjm.trans (Nat.le_of_succ_le D.hm)) c₀' (E j) D.h D.Θ D.ζ D.H
            (.triple j X z)‖ ≤
        Cn / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize D.S j X)) * D.η := by
  obtain ⟨c₀, a, Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hCct, hCn, hCd, hCM, hC₂₀, hB⟩ :=
    part12_term_bounds G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  refine ⟨c₀, a, Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hCct, hCn, hCd, hCM, hC₂₀, fun D hβ hcD n hn hR OD hDm
    hgood E βw j hj1 hjm c₀' α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET hCM' hδM hC1 hC2 X z hNt hTB => ?_⟩
  classical
  have hmk : D.m ≤ D.S.k := Nat.le_of_succ_le D.hm
  have hjk : j ≤ D.S.k := hjm.trans hmk
  obtain ⟨-, hp⟩ := mem_nearTerms_triple hjk D.m D.k hNt
  obtain ⟨⟨hXl, hX2⟩, hzT, hzX⟩ := (mem_nfPairs D.S hjk D.m D.k (X, z)).1 hp
  obtain ⟨hMem, hlv0⟩ := nearTerm_mem hn hR OD hDm hgood hj1 hjm hjk hNt hX2
  have hlv0' : D.m ≤ level D.S n X := hlv0
  have hX3 : X ⊆ cube3 D.S D.m D.k := fun w hw => by
    have := (mem_tilde_iff (S := D.S) hmk D.k 2).1 (hX2 hw)
    refine (mem_tilde_iff (S := D.S) hmk D.k 3).2 ?_
    have hs := stepSide_pos D.S D.m
    push_cast at this ⊢
    linarith
  refine ⟨hXl, hzX, hzT, hX2, ?_, ?_⟩
  · rcases (term_geometry_vi hn hR OD hMem).2 hTB with h | h
    · left; omega
    · right
      have hL1 : (1 : ℝ) ≤ D.S.L := by exact_mod_cast D.S.Lpos
      have : (D.S.L : ℝ) ^ (D.m - 1 - j) ≤ (D.S.L : ℝ) ^ (level D.S n X - 1 - j) :=
        pow_le_pow_right₀ hL1 (by omega)
      linarith
  · have hb := (hB D hβ hcD hj1 hjm c₀' hXl hX3 hα₀ hα₁ hα₀a hα₁a T z ⟨hzT, hzX⟩ hCM' hδM hC1 hC2).1 0
      (fun _ _ _ _ => dist_nonneg)
    have hnv : nearValue D.Q D.m D.k hjk c₀' (E j) D.h D.Θ D.ζ D.H (.triple j X z) =
        boxInt D.Q (cube0 D.S D.m D.k) hjk (nearTerm c₀' T.E X z) D.h
          (cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H) (cubeFieldA D.S D.Θ D.ζ D.H) := by
      simp only [nearValue, hET]
    rw [hnv, termWeight, one_mul]
    refine hb.trans (le_of_eq ?_)
    rw [zero_div, zero_sub, max_eq_left (by norm_num), mul_zero, Real.exp_zero, mul_one]

open Classical in
/-- **An action term of the part `⁽²⁾` treated directly**: `m ≤ j + N_t`, and `|𝗇_τ|` at the distance `0`. -/
theorem part2_pair_direct (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (β cζ : ℝ) (hcζ : 0 ≤ cζ) :
    ∃ c₀ a c₁₅ c₁₅' Cct Cn Cd CM C₂₀ : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < c₁₅ ∧ 0 < c₁₅' ∧ 0 < Cct ∧ 0 < Cn ∧ 0 < Cd ∧
      0 < CM ∧ 0 < C₂₀ ∧
    ∀ (D : CubeTermsData hG R₀ P₀ c₀), D.Q.βd = β → D.cζ = cζ →
    ∀ {n : ℕ} (hn : n + 1 ≤ D.S.k), 27 ≤ D.S.R →
    ∀ (OD : OldTermData D.S n) (hDm : D.m < n + 1) (hgood : IsGood D.S D.m D.k)
      (E : ℕ → TermFamily (N := N) D.S) (βw : ℕ → ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ D.m)
      (c₀' : ZoneChart D.S D.Q (cube0 D.S D.m D.k) j (hjm.trans (Nat.le_of_succ_le D.hm)))
      {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      3 * stepSide D.S D.m + sp D.S.L D.S.k j ≤ ellT D.S.L D.S.mT / 2 →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (D.S.L : ℝ) ^ D.S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (D.S.L : ℝ) ^ D.S.mM →
      Cct * (D.η + D.γ₀) ≤ 1 → Cct * (sp D.S.L D.S.k j / sp D.S.L D.S.k D.m) * (D.η + D.γ₀) ≤ min α₀ α₁ →
    ∀ {z : Site (SequenceAverages.N0 D.S)},
      OldTerm.pair j z ∈ nearTerms (hjm.trans (Nat.le_of_succ_le D.hm)) D.m D.k →
      ¬ TreatedByBox D.S OD (.pair j z) →
      z ∈ cube4Sites D.S j D.m D.k ∧ D.m ≤ j + OD.Nt ∧
      ‖termWeight βw (.pair j z) *
          nearValue D.Q D.m D.k (hjm.trans (Nat.le_of_succ_le D.hm)) c₀' (E j) D.h D.Θ D.ζ D.H (.pair j z)‖ ≤
        |βw j| * (Cn / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * D.η) := by
  obtain ⟨c₀, a, c₁₅, c₁₅', Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hc₁₅, hc₁₅', hCct, hCn, hCd, hCM, hC₂₀, hB⟩ :=
    part12_action_bounds G hG hGc hconn hN R₀ hL11 P₀ hP₀ β cζ hcζ
  refine ⟨c₀, a, c₁₅, c₁₅', Cct, Cn, Cd, CM, C₂₀, hc₀, ha, hc₁₅, hc₁₅', hCct, hCn, hCd, hCM, hC₂₀,
    fun D hβ hcD n hn hR OD hDm hgood E βw j hj1 hjm c₀' α₀ α₁ hα₀ hα₁ hα₀a hα₁a hsmall hCM' hδM hC1 hC2 z
      hNt hTB => ?_⟩
  classical
  have hmk : D.m ≤ D.S.k := Nat.le_of_succ_le D.hm
  have hjk : j ≤ D.S.k := hjm.trans hmk
  obtain ⟨-, hzB⟩ := mem_nearTerms_pair hjk D.m D.k hNt
  have hX2 : (OldTerm.pair (S := D.S) j z).set ⊆ cube2 D.S D.m D.k :=
    pairSet_sub_cube2 D.S hmk hj1 hjm D.k hsmall hzB
  have hlat : Blocks.InLat D.S.L j z := (Finset.mem_filter.1 hzB).2.1
  have hspj := Lattices.sp_pos (k := D.S.k) D.S.Lpos j
  have hzX : D.S.ef z ∈ (OldTerm.pair (S := D.S) j z).set := by
    show D.S.ef z ∈ cell (2 * sp D.S.L D.S.k j) (D.S.ef z)
    rw [mem_cell, sub_self, norm_zero]; positivity
  obtain ⟨-, hlv0⟩ := nearTerm_mem hn hR OD hDm hgood hj1 hjm hjk hNt hX2
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hlat, ?_⟩, ?_, ?_⟩
  · have h2 := hX2 hzX
    have := (mem_tilde_iff (S := D.S) hmk D.k 2).1 h2
    refine (mem_tilde_iff (S := D.S) hmk D.k 4).2 ?_
    have hs := stepSide_pos D.S D.m
    push_cast at this ⊢
    linarith
  · -- a cube of the side `2a_j` has the diameter at most `2a_j ≤ Ma_{λ−1}` once `j ≤ λ − 1`
    by_contra hlt
    push Not at hlt
    set lv := level D.S n (OldTerm.pair (S := D.S) j z).set with hlvdef
    have hlv0' : D.m ≤ lv := hlv0
    refine hTB ⟨by show j + 1 + OD.Nt ≤ lv; omega, fun x hx y hy => ?_⟩
    have hjlv : j ≤ lv - 1 := by omega
    have hx' : ‖x - D.S.ef z‖ ≤ sp D.S.L D.S.k j := by
      have := mem_cell.1 hx; linarith
    have hy' : ‖y - D.S.ef z‖ ≤ sp D.S.L D.S.k j := by
      have := mem_cell.1 hy; linarith
    have hxy : ‖x - y‖ ≤ 2 * sp D.S.L D.S.k j := by
      have e : x - y = (x - D.S.ef z) - (y - D.S.ef z) := by abel
      rw [e]
      linarith [norm_sub_le (x - D.S.ef z) (y - D.S.ef z)]
    refine hxy.trans ?_
    rw [stepSide_eq_pow_sp D.S hjlv]
    have h6 : (6 : ℝ) ≤ ((D.S.L ^ D.S.mM : ℕ) : ℝ) := by exact_mod_cast D.hM6
    have hpow : ((D.S.L ^ D.S.mM : ℕ) : ℝ) ≤ ((D.S.L ^ (D.S.mM + (lv - 1 - j)) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right D.S.Lpos (by omega)
    nlinarith
  · have hact : actSet D.S j z ⊆ cube3 D.S D.m D.k := actSet_sub_cube3 D.S D.Q D.hM D.hm D.k hjm hzB
    have hb := (hB D hβ hcD hj1 hjm c₀' hlat hact hα₀ hα₁ hα₀a hα₁a hCM' hδM hC1 hC2).1 0
      (fun _ _ _ _ => dist_nonneg)
    have hnv : nearValue D.Q D.m D.k hjk c₀' (E j) D.h D.Θ D.ζ D.H (.pair j z) =
        boxInt D.Q (cube0 D.S D.m D.k) hjk (fun B => actionW (hBase D.S.L j z) (zoneE c₀' (dataL hG _ B))) D.h
          (cubeFieldA D.S D.Θ (outerZeta D.S D.m D.k) D.H) (cubeFieldA D.S D.Θ D.ζ D.H) := rfl
    rw [hnv, termWeight, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left (hb.trans (le_of_eq ?_)) (abs_nonneg _)
    rw [zero_div, zero_sub, max_eq_left (by norm_num), mul_zero, Real.exp_zero, mul_one]

end RetainedSmallField
end CoreLean
