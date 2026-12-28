module

public import CoreLean.PolarisationDecay
public import CoreLean.NearActionV

@[expose] public section

/-! # The far action terms of the torus function

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison", thirdly: "the action terms: those
with `z ∉ 𝒵_□` have `X_z` at a distance of at least `2R − 2` from `b` and are bounded as in the first case".

* `inLat_sum_le`: a sum of a nonnegative function over the points `z` of `T^{(j)}` (fine sites with `InLat`) is at most
  the sum over all the sites of the level `j` (the embedding `ef` is injective and maps them to `T^{(j)}`).
* `far_action_point`: for `z ∈ T^{(j)}`, `z ∉ 𝒵_□`, a point of the support of `h_z` lies outside `□^{∼2}`, at the
  distance less than `a_j` from `z`, so `|z − y_□|_∞ > 3s − a_j`.
* `far_actions_bound`: the sum of the far action terms, by `prop:near-derivatives`(v) on the torus chart.
* `inLat_sum_le`, `far_action_point`, `far_actions_bound`. -/

open Set Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockFormDirichlet WalkLocal StepCubes RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **A sum over the points of `T^{(j)}` is at most the sum over the sites of the level `j`.** -/
lemma inLat_sum_le (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (F : Finset (Site (SequenceAverages.N0 S)))
    (hF : ∀ z ∈ F, Blocks.InLat S.L j z) (f : Tor (ellT S.L S.mT) → ℝ) (hf : ∀ w, 0 ≤ f w) :
    ∑ z ∈ F, f (S.ef z) ≤ ∑ y : Site (nn (hS S) S.mT S.k j), f (levelPoint S j y) := by
  classical
  have hinj : Set.InjOn S.ef (F : Set (Site (SequenceAverages.N0 S))) := fun a _ b _ h =>
    emb_injective S.Lpos (N0_eq S) h
  rw [← Finset.sum_image (f := f) hinj]
  have hlinj : Set.InjOn (levelPoint S j) ((Finset.univ : Finset (Site (nn (hS S) S.mT S.k j))) :
      Set (Site (nn (hS S) S.mT S.k j))) := fun a _ b _ h => by
    rw [← RetainedInteriorStraddling.levelCoordinates S hj a, h, RetainedInteriorStraddling.levelCoordinates S hj b]
  rw [← Finset.sum_image (f := f) hlinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => ?_) fun w _ _ => hf w
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
  have hT : S.ef z ∈ S.TL j := (inLat_iff S.Lpos (N0_eq S) z).1 (hF z hz)
  exact Finset.mem_image.2 ⟨crd S j (S.ef z), Finset.mem_univ _, levelPoint_crd S hj hT⟩

open Classical in
/-- **A point of `T^{(j)}` outside `𝒵_□` is at the distance more than `3s − a_j` from `y_□`.** -/
lemma far_action_point (S : SeqDom) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ)
    {z : Site (SequenceAverages.N0 S)} (hz : Blocks.InLat S.L j z) (hzn : z ∉ zBox S n k j) :
    3 * stepSide S n - sp S.L S.k j < ‖S.ef z - cornerPt S n k‖ := by
  classical
  have hex : ∃ x, hBase S.L j z x ≠ 0 ∧ S.ef x ∉ cube2 S n k := by
    by_contra h
    push Not at h
    apply hzn
    unfold zBox
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hz, h⟩
  obtain ⟨x, hx, hx2⟩ := hex
  have h2 : cube2 S n k = cell (2 * (((1 + 2 : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) :=
    tildeIter_stepCube S hnk k 2
  rw [h2, mem_cell] at hx2
  push Not at hx2
  push_cast at hx2
  have hxz : ‖S.ef x - S.ef z‖ ≤ sp S.L S.k j := by
    refine (pi_norm_le_iff_of_nonneg (sp_pos' (S := S) j).le).2 fun μ => ?_
    rw [ef_sub_norm]
    have h1 := hBase_ne_zero S.Lpos hx μ
    have h1' : (Blocks.cd (x μ - z μ) : ℝ) ≤ (S.L : ℝ) ^ j := by exact_mod_cast h1.le
    have ha := a0_pos S
    have hsp : sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := rfl
    rw [hsp]
    exact mul_le_mul_of_nonneg_right h1' ha.le
  have htri : ‖S.ef x - cornerPt S n k‖ ≤ ‖S.ef x - S.ef z‖ + ‖S.ef z - cornerPt S n k‖ := by
    have e : S.ef x - cornerPt S n k = (S.ef x - S.ef z) + (S.ef z - cornerPt S n k) := by abel
    rw [e]; exact norm_add_le _ _
  linarith

open Classical in
/-- **The far action terms of the torus function**: for `b` within `s + a_j` of `y_□`, the second derivatives at `0` of
the action terms with `z ∉ 𝒵_□` add up to at most `|β_j|(C₂₀/min{α₀, α₁})²·1600(c₁₅min{α₀, α₁})²·e^{6δ₆}
e^{−δ₆(R − 1)}Λ_a‖B₁‖‖B₂‖`, `δ₆ = δ_P/2` (`prop:near-derivatives`(v) on the torus chart with `G_z` on `X'_z`,
`far_action_point`, `inLat_sum_le`, `lattice_exp_sum`). -/
theorem far_actions_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ c₂₀ C₂₀ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < c₂₀ ∧ 0 < C₂₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k) (c_u : ZoneChart S Q univ j hj) {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ →
      α₀ ≤ a₆ → α₁ ≤ a₆ → c₁₅ * min α₀ α₁ ≤ 1 / 32 →
    ∀ {n : ℕ} (_ : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (_ : j ≤ n) (βj : ℝ)
      (B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (b b' : LBond (zoneT S Q univ j hj)),
      (∀ cb, B₁ cb ≠ 0 → cb = b) → (∀ cb, B₂ cb ≠ 0 → cb = b') →
      ‖(show Tor (ellT S.L S.mT) from b.val.2.1) - cornerPt S n k‖ ≤ stepSide S n + sp S.L S.k j →
      ‖∑ z ∈ Finset.univ.filter (fun z : Site (SequenceAverages.N0 S) => Blocks.InLat S.L j z ∧ z ∉ zBox S n k j),
          iteratedFDeriv ℂ 2 (fun B => -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B))) 0
            ![B₁, B₂]‖ ≤
        |βj| * (C₂₀ / min α₀ α₁) ^ 2 * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * Real.exp (6 * (P₀.δ / 2)) *
          Real.exp (-(P₀.δ / 2) * (ngR S n j - 1)) *
          (2 / (1 - Real.exp (-(P₀.δ / 2 / 2 / 4)))) ^ 4 * (‖B₁‖ * ‖B₂‖) := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, hC₂₀, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, hC₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd j hj1 hj c_u α₀ α₁ hα₀ hα₁ hα₀6 hα₁6 hc32 n hnk k hjn βj B₁ B₂ b b' hB₁ hB₂ hb
  have hδ₀ : 0 < P₀.δ / 2 := by have := P₀.δ_pos; positivity
  set δ₀ := P₀.δ / 2 with hδ₀d
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  have hx0 : 0 ≤ c₁₅ * min α₀ α₁ := by positivity
  have hsp := sp_pos' (S := S) j
  have ha0 := a0_pos S
  set Sb := 1600 * (c₁₅ * min α₀ α₁) ^ 2 with hSb
  have hSb0 : 0 ≤ Sb := by positivity
  set Λa := (2 / (1 - Real.exp (-(δ₀ / 2 / 4)))) ^ 4 with hΛa
  have hgeo : 0 < 1 - Real.exp (-(δ₀ / 2 / 4)) := sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))
  have hΛa0 : 0 ≤ Λa := pow_nonneg (div_nonneg zero_le_two hgeo.le) 4
  set Kz := |βj| * (C₂₀ / min α₀ α₁) ^ 2 * Sb * Real.exp (6 * δ₀) * Real.exp (-δ₀ * (ngR S n j - 1)) *
    (‖B₁‖ * ‖B₂‖) with hKz
  have hKz0 : 0 ≤ Kz := by positivity
  have hRHS : |βj| * (C₂₀ / min α₀ α₁) ^ 2 * Sb * Real.exp (6 * δ₀) * Real.exp (-δ₀ * (ngR S n j - 1)) * Λa *
      (‖B₁‖ * ‖B₂‖) = Kz * Λa := by rw [hKz]; ring
  rw [hRHS]
  -- the trivial cases
  by_cases h0 : B₁ = 0 ∨ B₂ = 0
  · have hz : ∀ z : Site (SequenceAverages.N0 S),
        iteratedFDeriv ℂ 2 (fun B => -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B))) 0
          ![B₁, B₂] = 0 := fun z => by
      rcases h0 with h | h
      · rw [h]; exact (iteratedFDeriv ℂ 2 _ 0).map_coord_zero (0 : Fin 2) rfl
      · rw [h]; exact (iteratedFDeriv ℂ 2 _ 0).map_coord_zero (1 : Fin 2) rfl
    simp only [hz, Finset.sum_const_zero, norm_zero]
    exact mul_nonneg hKz0 hΛa0
  push Not at h0
  obtain ⟨hB₁0, -⟩ := h0
  have hb0 : B₁ b ≠ 0 := by
    intro hb0; apply hB₁0; funext cb; by_contra hcb; have e := hB₁ cb hcb; subst e; exact hcb hb0
  -- the bound of a term
  have hU := isCubeUnion_univ S S.mM (j - 1)
  obtain ⟨hv, -, -⟩ := hND S Q hSL hSame hϱ hM hβd (n := j) hj hj1 le_rfl hU c_u
  have hzin : ∀ z : Site (SequenceAverages.N0 S), S.ef z ∈ actSet S j z := fun z μ => by
    rw [sub_self, Pi.zero_apply, norm_zero]; positivity
  have hterm : ∀ z ∈ Finset.univ.filter (fun z : Site (SequenceAverages.N0 S) =>
      Blocks.InLat S.L j z ∧ z ∉ zBox S n k j),
      ‖iteratedFDeriv ℂ 2 (fun B => -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B))) 0
        ![B₁, B₂]‖ ≤ Kz * Real.exp (-(δ₀ / 2 * (dist (S.ef z) b.val.2.1 / sp S.L S.k j))) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    obtain ⟨hlt, -, hAnF, hDerF, -⟩ := hv (X' := actSet S j z) (fun _ _ w hw => absurd (mem_univ w) hw)
      (Sb := Sb) hα₀ hα₁ hα₀6 hα₁6 (actF S j z)
      (fun A hA => ⟨actF_analyticAt S j z A, actF_bound S z hx0 hc32 A hA⟩)
    have hev : (fun B => -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B))) =ᶠ[𝓝 0]
        fun B => (-(βj : ℂ)) • actF S j z (zoneHK c_u B) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : (0 : ℝ) < 2 * c₂₀ * min α₀ α₁))]
        with B hB
      rw [zoneE_eq c_u ((mem_ball_zero_iff.1 hB).trans hlt)]
      rfl
    have hcd : ContDiffAt ℂ 2 (fun B => actF S j z (zoneHK c_u B)) 0 :=
      (hAnF 0 (by rw [norm_zero]; positivity)).1.contDiffAt
    rw [((hev.iteratedFDeriv ℂ 2).self_of_nhds), iteratedFDeriv_const_smul_apply' hcd, smul_apply, norm_smul,
      norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hD := hDerF 2 (by norm_num) (by norm_num) 0 (by rw [norm_zero]; positivity) ![B₁, B₂] 0
    have hprod : ∏ l, ‖(![B₁, B₂] : Fin 2 → LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) l‖ =
        ‖B₁‖ * ‖B₂‖ := by rw [Fin.prod_univ_two]; rfl
    rw [hprod] at hD
    -- the distance of `X'_z` from `b`
    have hdiam : ∀ p ∈ actSet S j z, ∀ q ∈ actSet S j z, dist p q ≤ 6 * sp S.L S.k j := by
      intro p hp q hq
      have hLj : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
      have h3 : ((S.L : ℝ) ^ j + 2) * a0 S ≤ 3 * sp S.L S.k j := by
        have hspj : sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := rfl
        rw [hspj]; nlinarith
      have hp' : ‖p - S.ef z‖ ≤ 3 * sp S.L S.k j :=
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 hp).trans h3
      have hq' : ‖q - S.ef z‖ ≤ 3 * sp S.L S.k j :=
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 hq).trans h3
      rw [dist_eq_norm]
      have e : p - q = (p - S.ef z) - (q - S.ef z) := by abel
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith)
    have hsd := supportDist_ge_point (zoneT S Q univ j hj) (actSet S j z) j
      ((![B₁, B₂] : Fin 2 → LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) 0) hdiam (hzin z)
      ⟨z, b, hzin z, hb0⟩ (cb₀ := b) hB₁
    -- `z` is far from `b`
    have hfar := far_action_point S hnk k j hz.2.1 hz.2.2
    have hdn : dist (S.ef z) b.val.2.1 = ‖S.ef z - (show Tor (ellT S.L S.mT) from b.val.2.1)‖ := dist_eq_norm _ _
    have hdzb : 2 * stepSide S n - 2 * sp S.L S.k j ≤ dist (S.ef z) b.val.2.1 := by
      rw [hdn]
      have htri : ‖S.ef z - cornerPt S n k‖ ≤ ‖S.ef z - (show Tor (ellT S.L S.mT) from b.val.2.1)‖ +
          ‖(show Tor (ellT S.L S.mT) from b.val.2.1) - cornerPt S n k‖ := by
        have e : S.ef z - cornerPt S n k = (S.ef z - (show Tor (ellT S.L S.mT) from b.val.2.1)) +
            ((show Tor (ellT S.L S.mT) from b.val.2.1) - cornerPt S n k) := by abel
        rw [e]; exact norm_add_le _ _
      linarith
    have hs : stepSide S n = ngR S n j * sp S.L S.k j := stepSide_eq_ngR S hjn
    have ht : 2 * ngR S n j - 2 ≤ dist (S.ef z) b.val.2.1 / sp S.L S.k j := by
      rw [le_div_iff₀ hsp]; rw [hs] at hdzb; linarith
    have hexp : Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q univ j hj) (actSet S j z) j
        ((![B₁, B₂] : Fin 2 → LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) 0)) ≤
        Real.exp (6 * δ₀) * Real.exp (-δ₀ * (ngR S n j - 1)) *
          Real.exp (-(δ₀ / 2 * (dist (S.ef z) b.val.2.1 / sp S.L S.k j))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hsd' : (dist (S.ef z) b.val.2.1 - 6 * sp S.L S.k j) / sp S.L S.k j ≤
          supportDist (zoneT S Q univ j hj) (actSet S j z) j
            ((![B₁, B₂] : Fin 2 → LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) 0) := hsd
      have e6 : 6 * sp S.L S.k j / sp S.L S.k j = 6 := by field_simp
      rw [sub_div, e6] at hsd'
      rw [← hδ₀d]
      nlinarith
    calc |βj| * ‖iteratedFDeriv ℂ 2 (fun B => actF S j z (zoneHK c_u B)) 0 ![B₁, B₂]‖
        ≤ |βj| * ((C₂₀ / min α₀ α₁) ^ 2 * Sb * Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q univ j hj)
            (actSet S j z) j ((![B₁, B₂] : Fin 2 → LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) 0)) *
            (‖B₁‖ * ‖B₂‖)) := mul_le_mul_of_nonneg_left hD (abs_nonneg _)
      _ ≤ |βj| * ((C₂₀ / min α₀ α₁) ^ 2 * Sb * (Real.exp (6 * δ₀) * Real.exp (-δ₀ * (ngR S n j - 1)) *
            Real.exp (-(δ₀ / 2 * (dist (S.ef z) b.val.2.1 / sp S.L S.k j)))) * (‖B₁‖ * ‖B₂‖)) := by
          gcongr
      _ = Kz * Real.exp (-(δ₀ / 2 * (dist (S.ef z) b.val.2.1 / sp S.L S.k j))) := by rw [hKz]; ring
  -- the sums
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hKz0
  have hbT : b.val.2.1 ∈ S.TL j := by
    have := b.property.2.1
    rw [show b.val.1 = j from zone_univ_scale S Q hj b] at this
    exact this
  refine (inLat_sum_le S hj _ (fun z hz => (Finset.mem_filter.1 hz).2.1)
    (fun w => Real.exp (-(δ₀ / 2 * (dist w b.val.2.1 / sp S.L S.k j)))) fun w => (Real.exp_pos _).le).trans ?_
  exact lattice_exp_sum S hj hbT (c := δ₀ / 2) (by positivity)

end RetainedSmallField
end CoreLean

end
