module

public import CoreLean.NearFunctionArith
public import CoreLean.NearFunctionA
public import CoreLean.NearFunctionBnd
public import CoreLean.NearFnSum2

@[expose] public section

/-! # The hypotheses (a) and (b) of `lem:near-cancellation` for the near function

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(b)".

* `isBounded_cube`, `nfX_nonempty`, `nfX_bounded`: the sets of the terms are nonempty and bounded.
* `nfXt_near`, `nfXt_site`: the torus sets of the terms lie within `(7/2)Ra_j` of `y_□` and contain a fine site.
* `nf_sum1_of`, `nf_sum2_of`: the two parts of `eq:near-cancellation-sum`, with the bounds of `nf_sum_pairs`,
  `nf_sum_actions`, `nf_sum2_pairs`; the action terms have `diam X_z ⩽ 42 < R` (`diam_npt_actSet`).
* `nf_bnd_of`: the bound (b) of a term from the decay of `nf_terms` (`bnd_of_decay`). -/

open Set Metric
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational PairConcrete StepCubes RetainedNear

/-- **A cube of `ℝ⁴` is bounded.** -/
lemma isBounded_cube (q : P) (s : ℝ) : Bornology.IsBounded (RetainedNear.cube q s) := by
  rw [Metric.isBounded_iff]
  refine ⟨4 * |s| + 4 * |s|, fun x hx y hy => ?_⟩
  rw [EuclideanSpace.dist_eq]
  have hi : ∀ i, dist (x i) (y i) ≤ 2 * |s| := fun i => by
    rw [Real.dist_eq]
    have h1 := hx i; have h2 := hy i
    have := le_abs_self s
    calc |x i - y i| = |(x i - q i) - (y i - q i)| := by ring_nf
      _ ≤ |x i - q i| + |y i - q i| := abs_sub _ _
      _ ≤ 2 * |s| := by linarith
  have hsum : ∑ i, dist (x i) (y i) ^ 2 ≤ (4 * |s|) ^ 2 := by
    calc ∑ i, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin 4, (2 * |s|) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hi i) 2
      _ = (4 * |s|) ^ 2 := by simp; ring
  calc Real.sqrt (∑ i, dist (x i) (y i) ^ 2) ≤ Real.sqrt ((4 * |s|) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 4 * |s| := Real.sqrt_sq (by positivity)
    _ ≤ 4 * |s| + 4 * |s| := by have := abs_nonneg s; linarith

variable {S : SeqDom} {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} {hj : j ≤ S.k}

lemma ef_mem_actSet (z : Site (SequenceAverages.N0 S)) : S.ef z ∈ actSet S j z := fun μ => by
  have ha := (eta_pos (k := S.k) S.Lpos)
  rw [sub_self]; simp only [Pi.zero_apply, norm_zero]; positivity

/-- **The sets of the terms are nonempty.** -/
lemma nfX_nonempty (i : NFIdx S hj n k) : (nfX k i).Nonempty := by
  rcases i with ⟨p, hp⟩ | ⟨z, hz⟩
  · rw [mem_nfPairs] at hp
    exact ⟨_, Set.mem_image_of_mem _ hp.2.2⟩
  · exact ⟨_, Set.mem_image_of_mem _ (ef_mem_actSet z)⟩

/-- **The sets of the terms are bounded.** -/
lemma nfX_bounded (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT) (i : NFIdx S hj n k) :
    Bornology.IsBounded (nfX k i) := by
  refine (isBounded_cube nq (8 * ngR S n j)).subset ?_
  rcases i with ⟨p, hp⟩ | ⟨z, hz⟩ <;>
  · rintro _ ⟨w, -, rfl⟩
    exact npt_mem_cube8 k hℓ w

/-- `nfX = npt '' nfXt`. -/
lemma nfX_eq (i : NFIdx S hj n k) : nfX k i = npt S n k j '' nfXt S i := by
  rcases i with i | i <;> rfl

/-- **The torus sets of the terms lie within `(7/2)Ra_j` of `y_□`.** -/
lemma nfXt_near (hn : n ≤ S.k) (hjn : j ≤ n) (hR6 : 6 ≤ ngR S n j) (i : NFIdx S hj n k) :
    ∀ p ∈ nfXt S i, ‖p - cornerPt S n k‖ ≤ 7 / 2 * ngR S n j * sp S.L S.k j := by
  rcases i with ⟨p, hp⟩ | ⟨z, hz⟩
  · intro w hw
    rw [mem_nfPairs] at hp
    have h2 : cube2 S n k = cell (2 * (((1 + 2 : ℕ) : ℝ) * stepSide S n)) (cornerPt S n k) :=
      tildeIter_stepCube S hn k 2
    have hw2 := hp.1.2 hw
    rw [h2, mem_cell] at hw2
    push_cast at hw2
    rw [stepSide_eq_ngR S hjn] at hw2
    have := sp_pos' (S := S) j
    have := ngR_ge_one S n j
    nlinarith
  · exact actSet_near k hn hjn hR6 hz

/-- **The torus sets of the terms contain a fine site.** -/
lemma nfXt_site (i : NFIdx S hj n k) : ∃ x₀ : Site (SequenceAverages.N0 S), S.ef x₀ ∈ nfXt S i := by
  rcases i with ⟨p, hp⟩ | ⟨z, hz⟩
  · rw [mem_nfPairs] at hp
    refine ⟨crd S 0 p.2, ?_⟩
    rw [BlockFormDirichlet.LayerBump.ef_crd0 S (SFBounds.T_zero_of_mem S hp.2.1)]
    exact hp.2.2
  · exact ⟨z, ef_mem_actSet z⟩

open Classical in
/-- **The first part of `eq:near-cancellation-sum`.** -/
lemma nf_sum1_of (hn : n ≤ S.k) (hjn : j ≤ n) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    (hR6 : 6 ≤ ngR S n j) {x : P} (hx : x ∈ RetainedNear.cube nq (4 * ngR S n j)) {E₀ κ δ Φz : ℝ} (hE₀ : 0 ≤ E₀)
    (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ) (hδ : 0 < δ) (hδM : δ * (S.L : ℝ) ^ S.mM ≤ 1 / 512)
    (hδ1 : δ ≤ 1 / 512) (hΦz : 0 ≤ Φz) :
    ∑ i : NFIdx S hj n k, nfPhi (S := S) E₀ κ Φz i * (2 + diam (nfX k i)) ^ 16 *
        Real.exp (-δ * infDist x (nfX k i) / 64) ≤
      E₀ * (9 * (S.L : ℝ) ^ S.mM) ^ 16 * (16 ! : ℝ) * Real.exp 5 * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
        (2 / (1 - Real.exp (-(δ / 64 / 4)))) ^ 4 +
      Φz * 44 ^ 16 * Real.exp 1 * (2 / (1 - Real.exp (-(δ / 64 / 4)))) ^ 4 := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ p : {p // p ∈ nfPairs S hj n k}, nfPhi (S := S) E₀ κ Φz (Sum.inl p) *
      (2 + diam (nfX k (hj := hj) (Sum.inl p))) ^ 16 * Real.exp (-δ * infDist x (nfX k (hj := hj) (Sum.inl p)) / 64) =
      ∑ p ∈ nfPairs S hj n k, E₀ * Real.exp (-κ * linearSize S j p.1) * (2 + diam (npt S n k j '' p.1)) ^ 16 *
        Real.exp (-δ * infDist x (npt S n k j '' p.1) / 64) :=
    Finset.sum_coe_sort (nfPairs S hj n k) (fun p => E₀ * Real.exp (-κ * linearSize S j p.1) *
      (2 + diam (npt S n k j '' p.1)) ^ 16 * Real.exp (-δ * infDist x (npt S n k j '' p.1) / 64))
  have h2 : ∑ z : {z // z ∈ zBox S n k j}, nfPhi (S := S) E₀ κ Φz (hj := hj) (Sum.inr z) *
      (2 + diam (nfX k (hj := hj) (Sum.inr z))) ^ 16 * Real.exp (-δ * infDist x (nfX k (hj := hj) (Sum.inr z)) / 64) =
      ∑ z ∈ zBox S n k j, Φz * (2 + diam (npt S n k j '' actSet S j z)) ^ 16 *
        Real.exp (-δ * infDist x (npt S n k j '' actSet S j z) / 64) :=
    Finset.sum_coe_sort (zBox S n k j) (fun z => Φz * (2 + diam (npt S n k j '' actSet S j z)) ^ 16 *
        Real.exp (-δ * infDist x (npt S n k j '' actSet S j z) / 64))
  rw [h1, h2]
  exact add_le_add (nf_sum_pairs k hn hjn hj hℓ hx hE₀ hκ hδ hδM) (nf_sum_actions k hn hjn hj hℓ hR6 hx hΦz hδ hδ1)

open Classical in
/-- **The second part of `eq:near-cancellation-sum`**: only the domains with `diam X ⩾ R` contribute, the sets of the
action terms having diameter at most `42 < R`. -/
lemma nf_sum2_of (hn : n ≤ S.k) (hjn : j ≤ n) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    (hR43 : 43 ≤ ngR S n j) {x : P} (hx : x ∈ RetainedNear.cube nq (4 * ngR S n j)) {E₀ κ δ Φz : ℝ}
    (hE₀ : 0 ≤ E₀) (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ) (hδ : 0 < δ)
    (hδM : δ * (S.L : ℝ) ^ S.mM ≤ 1 / 512) :
    ∑ i ∈ Finset.univ.filter (fun i : NFIdx S hj n k => ngR S n j ≤ diam (nfX k i)),
        nfPhi (S := S) E₀ κ Φz i * (2 + diam (nfX k i)) ^ 16 * Real.exp (-δ * infDist x (nfX k i) / 64) ≤
      Real.exp (2 - ngR S n j / (7 * (S.L : ℝ) ^ S.mM)) *
        (E₀ * (9 * (S.L : ℝ) ^ S.mM) ^ 16 * (16 ! : ℝ) * Real.exp 5 * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
          (2 / (1 - Real.exp (-(δ / 64 / 4)))) ^ 4) := by
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  have hact : ∑ z : {z // z ∈ zBox S n k j}, (if ngR S n j ≤ diam (nfX k (hj := hj) (Sum.inr z)) then
      nfPhi (S := S) E₀ κ Φz (hj := hj) (Sum.inr z) * (2 + diam (nfX k (hj := hj) (Sum.inr z))) ^ 16 *
        Real.exp (-δ * infDist x (nfX k (hj := hj) (Sum.inr z)) / 64) else 0) = 0 :=
    Finset.sum_eq_zero fun z _ => by
      have hd : diam (nfX k (hj := hj) (Sum.inr z)) ≤ 42 :=
        diam_npt_actSet k hℓ hn hjn (by linarith) z.2
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by linarith))]
  have hpair : ∑ p : {p // p ∈ nfPairs S hj n k}, (if ngR S n j ≤ diam (nfX k (hj := hj) (Sum.inl p)) then
      nfPhi (S := S) E₀ κ Φz (Sum.inl p) * (2 + diam (nfX k (hj := hj) (Sum.inl p))) ^ 16 *
        Real.exp (-δ * infDist x (nfX k (hj := hj) (Sum.inl p)) / 64) else 0) =
      ∑ p ∈ (nfPairs S hj n k).filter (fun p => ngR S n j ≤ diam (npt S n k j '' p.1)),
        E₀ * Real.exp (-κ * linearSize S j p.1) * (2 + diam (npt S n k j '' p.1)) ^ 16 *
          Real.exp (-δ * infDist x (npt S n k j '' p.1) / 64) := by
    rw [Finset.sum_filter]
    exact Finset.sum_coe_sort (nfPairs S hj n k) (fun p => if ngR S n j ≤ diam (npt S n k j '' p.1) then
      E₀ * Real.exp (-κ * linearSize S j p.1) * (2 + diam (npt S n k j '' p.1)) ^ 16 *
        Real.exp (-δ * infDist x (npt S n k j '' p.1) / 64) else 0)
  rw [hact, hpair, add_zero]
  exact nf_sum2_pairs k hn hjn hj hℓ hx hE₀ hκ hδ hδM

section bnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {Q : PairSetting hG S}

/-- **The bound (b) of a term** from the decay of `nf_terms`, with numbers which are at most `Φ` and `C_Φ/r`. -/
lemma nf_bnd_of (hn : n ≤ S.k) (hjn : j ≤ n) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    (hR6 : 6 ≤ ngR S n j) (i : NFIdx S (hjn.trans hn) n k)
    (W : (LBond (zoneT S Q (cube0 S n k) j (hjn.trans hn)) → G.lieCSubmodule hG) → ℂ)
    {Φ₁ Cr₁ r₁ Φ Cr δ δ₆ r : ℝ} (hΦ₁ : 0 ≤ Φ₁) (hCr₁ : 0 ≤ Cr₁) (hΦ : Φ₁ ≤ Φ) (hCr : Cr₁ ≤ Cr) (hr : r ≤ r₁)
    (hδ0 : 0 ≤ δ) (hδ : 7 * δ ≤ δ₆)
    (hdec : ∀ m, 1 ≤ m → m ≤ 5 → ∀ B, ‖B‖ ≤ r₁ →
      ∀ (v : Fin m → LBond (zoneT S Q (cube0 S n k) j (hjn.trans hn)) → G.lieCSubmodule hG) (i₀ : Fin m),
        ‖iteratedFDeriv ℂ m W B v‖ ≤ Cr₁ ^ m * Φ₁ *
          Real.exp (-δ₆ * supportDist (zoneT S Q (cube0 S n k) j (hjn.trans hn)) (nfXt S i) j (v i₀)) *
            ∏ l, ‖v l‖)
    (m : ℕ) (hm1 : 1 ≤ m) (hm4 : m ≤ 4) (B : LBond (zoneT S Q (cube0 S n k) j (hjn.trans hn)) → G.lieCSubmodule hG)
    (hB : ‖B‖ ≤ r) (Bs : Fin m → LBond (zoneT S Q (cube0 S n k) j (hjn.trans hn)) → G.lieCSubmodule hG) (i' : Fin m)
    (D : ℝ) (hD : ∀ c, Bs i' c ≠ 0 → D ≤ infDist (npt S n k j c.val.2.1) (nfX k i)) :
    ‖iteratedFDeriv ℂ m W B Bs‖ ≤ Φ * Cr ^ m * Real.exp (-δ * D) * ∏ l, ‖Bs l‖ := by
  obtain ⟨x₀, hx₀⟩ := nfXt_site k i
  have h := bnd_of_decay (Q := Q) (k := k) (hj := hjn.trans hn) hℓ (nfXt_near k hn hjn hR6 i) hx₀ W hΦ₁ hCr₁ hδ0 hδ
    hdec m hm1 hm4 B (hB.trans hr) Bs i' D (fun c hc => by rw [← nfX_eq]; exact hD c hc)
  refine h.trans ?_
  have hP : 0 ≤ ∏ l, ‖Bs l‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hpow : Cr₁ ^ m ≤ Cr ^ m := pow_le_pow_left₀ hCr₁ hCr m
  have : Φ₁ * Cr₁ ^ m ≤ Φ * Cr ^ m := mul_le_mul hΦ hpow (by positivity) (hΦ₁.trans hΦ)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (Real.exp_pos _).le) hP

end bnd

end RetainedSmallField
end CoreLean

end
